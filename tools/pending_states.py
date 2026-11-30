"""Match the public submission status and desk exclusions to each open revision."""
import json
import os
import re
import sys
import time
from datetime import datetime, timezone
from pathlib import Path


def write_flags(name, numbers):
    Path(name).write_text(json.dumps(dict.fromkeys(numbers, True)))


def matching_checks(path, heads, accepted_only=False):
    matched = set()
    for line in path.open():
        fields = line.rstrip("\n").split("\t")
        if len(fields) < 7:
            continue
        title = re.fullmatch(r"(?:check-proof|batch) #([0-9]+)", fields[6])
        if not title or title[1] not in heads:
            continue
        if accepted_only:
            # Only a finished green check of the exact current revision counts.
            if heads[title[1]] and fields[1] == heads[title[1]] and fields[5] == "success":
                matched.add(title[1])
        elif not heads[title[1]] or fields[1] == heads[title[1]]:
            matched.add(title[1])
    return matched


def accepted_window(root, now):
    """Hours a Lean-accepted submission stays on the desk's list. 0 when the control is absent, malformed or expired."""
    try:
        fields = (root / "base/.github/pending-accepted-window").read_text().split()
    except OSError:
        return 0
    if len(fields) != 3 or fields[0] != "use" or not re.fullmatch(r"[1-9][0-9]{0,2}", fields[1]) or \
            not re.fullmatch(r"[1-9][0-9]{9}", fields[2]) or now >= int(fields[2]):
        return 0
    return min(int(fields[1]), 168)


def write_held(root, created, heads, rejected, now):
    # The desk's list drops a pull request 12 hours after it was opened, so an abandoned one cannot keep its
    # problem away from everyone. A revision whose check is green and still waits for the merger is not
    # abandoned: while verdicts take longer than 12 hours, keep it listed (bounded) so the desk does not hand
    # the same problem out again. Desk list only: verdicts, merges and credit never read this file.
    held = set()
    hours = accepted_window(root, now)
    queue = root / "queue.tsv"
    if hours and queue.exists():
        cutoff = datetime.fromtimestamp(now - hours * 3600, timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        accepted = matching_checks(queue, heads, accepted_only=True)
        # Admission publishes the worker row before removing it from the saved queue. Read in that order
        # (queue first, workers second) so handing off a green check cannot free its problem on the desk.
        for slot in root.glob("pending-slot.*.tsv"):
            try:
                accepted.update(matching_checks(slot, heads, accepted_only=True))
            except FileNotFoundError:
                continue  # The worker finished between listing and opening its row.
        held = {n for n in accepted - rejected if isinstance(created.get(n), str) and created[n] > cutoff}
    write_flags("st_held.json", held)


def write_reasons(root, heads, current):
    reasons = {}
    # Rows recovered at cold start precede this runner's decisions. A new decision wins.
    for name in ("reasons.recovered.jsonl", "reasons.jsonl"):
        try:
            with (root / name).open("rb") as journal:
                for line in journal:
                    try:
                        row = json.loads(line)
                    except (ValueError, UnicodeError):
                        continue  # A worker may still be appending the last line.
                    if not isinstance(row, dict) or type(row.get("pr")) is not int:
                        continue
                    number = str(row["pr"])
                    reason, head = row.get("reason"), row.get("head")
                    if number not in heads or not isinstance(reason, str) or not reason:
                        continue
                    if head and head == heads[number] and number in current:
                        reasons[number] = {"reason": reason, "reasonHead": head}
                    elif name == "reasons.jsonl" and head is None and heads[number] is None:
                        # Both came from the legacy format. Display the text without persisting a binding.
                        reasons[number] = {"reason": reason}
        except OSError:
            continue  # Feedback is optional. The live queue and desk still publish.
    Path("st_reasons.json").write_text(json.dumps(reasons))


def publish_flags(root, listing, now=None):
    heads = {}
    created = {}
    for line in listing.open():
        row = json.loads(line)
        # Stored rows from before the index included the head retain their previous status
        # until the next update or periodic complete census refreshes them.
        head = row.get("head")
        if head is not None and not re.fullmatch(r"[0-9a-f]{40}", head):
            raise ValueError("invalid submitted head")
        heads[str(row["number"])] = head
        created[str(row["number"])] = row.get("created_at")
    rejected_file = root / "rejected.txt"
    rejected = set(rejected_file.read_text().splitlines()) & heads.keys() if rejected_file.exists() else set()
    previous, current = set(), set()
    with os.scandir(root / "done") as receipts:
        for receipt in receipts:
            match = re.fullmatch(r"pr\.([0-9]+)\.([0-9a-f]{40})", receipt.name)
            if match and match[1] in rejected and heads[match[1]]:
                if heads[match[1]] == match[2]:
                    current.add(match[1])
                else:
                    previous.add(match[1])
    # A historical refusal accompanied by a receipt only for an older revision
    # cannot free the current target or tell the contributor to fix it again.
    rejected -= previous - current
    write_flags("st_rejected.json", rejected)
    write_held(root, created, heads, rejected, int(time.time()) if now is None else now)
    write_reasons(root, heads, current)
    write_flags("st_checking.json", matching_checks(root / "prev_inprog.tsv", heads))
    write_flags("st_verdict.json", matching_checks(root / "queue.tsv", heads))


if __name__ == "__main__":
    publish_flags(Path(sys.argv[1]), Path(sys.argv[2]))
