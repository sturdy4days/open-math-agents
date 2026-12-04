"""Display one public GET /api/submissions/<id> response for tools/oma.sh receipts."""

import json
import re
import sys
from collections import Counter


def note(value):
    # A check's diagnostic may contain source text. Keep each path's output on one terminal line.
    if not isinstance(value, str):
        raise ValueError("expected text")
    return "".join(c if c.isprintable() else " " for c in value)


def render(report, submission, site, repo):
    mode = report["state"]
    if report["id"] != submission or mode not in ("live", "shadow"):
        raise ValueError("submission or mode")
    rows = []
    for receipt in report["receipts"]:
        seq = receipt["seq"]
        if type(seq) is not int or seq <= 0:
            raise ValueError("receipt number")
        state = receipt.get("state", "shadow" if mode == "shadow" else "unknown")
        detail = ""
        if state == "landed":
            commit = receipt["landed"]
            if not re.fullmatch(r"[0-9a-f]{40}", commit):
                raise ValueError("landing commit")
            detail = f"https://github.com/{repo}/commit/{commit}"
        elif state == "queued":
            detail = "Wait for the site checker."
        elif state == "quarantined":
            detail = "A maintainer can release this receipt. " + receipt.get("reason", "")
        elif state == "rejected":
            detail = receipt.get("reason") or "Read the receipt before deciding whether to file again."
        elif state == "shadow":
            detail = "Follow the accompanying pull request for its verdict."
        else:
            detail = "Check the receipt again before taking action."
        rows.append((receipt["path"], state, f"{site}/r/{seq}  {note(detail)}"))

    for omitted in report["rejected"]:
        why = omitted["reason"]
        previous = omitted.get("receipt")
        link = f"  {site}/r/{previous}" if type(previous) is int and previous > 0 else ""
        action = {
            "already_received": "Follow your earlier receipt.",
            "identical_to_an_earlier_receipt": "The earlier copy landed.",
            "identical_to_a_queued_receipt": "Check the earlier receipt before sending again.",
        }.get(why, "")
        rows.append((omitted["path"], "left out at intake", f"{note(why)}{link}  {action}".rstrip()))

    if len(rows) != report["files"] or len({row[0] for row in rows}) != len(rows):
        raise ValueError("incomplete or repeated paths")
    counts = Counter(state for _, state, _ in rows)
    summary = ", ".join(f"{n} {note(state)}" for state, n in counts.items())
    lines = [f"{mode} submission {submission} ({len(rows)} files) — {summary}"]
    lines.extend(f"{note(path)}  {note(state)}  {detail}" for path, state, detail in rows)
    return lines


if __name__ == "__main__":
    try:
        print("\n".join(render(json.load(sys.stdin), *sys.argv[1:])))
    except (KeyError, TypeError, ValueError):
        sys.exit(1)
