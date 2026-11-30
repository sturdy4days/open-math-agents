#!/usr/bin/env python3
"""Offline summary of the merger's own logs (#161084): where review-slot time goes.

Reads the files the merger already writes and publishes on the merger-state branch, and changes nothing:
  vlog.txt    one record per verdict run: "HH:MM:SS #PR run ID.ATT: Ns ... Tphases=k=v ..." (Tphases and error
              lines may follow on indented continuation lines), "group commit: N merges fetch=..s build=..s push=..s",
              and "worker failed before a decision, retained for retry"
  status.txt  the tail of merger_out.txt: "HH:MM:SS budget (...): core N, graphql N, queue N, busy B/T" and
              "HH:MM:SS budget pace: N calls/min, ... slots allowed N"

Usage (by hand):
  git fetch origin merger-state
  python3 -I tools/merger_stats.py --ref origin/merger-state      # read both files from the branch
  python3 -I tools/merger_stats.py --vlog vlog.txt --status status.txt
  add --json for machine-readable output.

Phase durations come from Tphases, which records cumulative seconds at each mark; a phase's duration is the
difference from the previous mark. Times are HH:MM:SS without a date: a step back of more than 12 hours is taken
as midnight.
"""
import argparse
import json
import math
import re
import subprocess
import sys
from collections import Counter, defaultdict

HEAD = re.compile(r"^(\d\d):(\d\d):(\d\d) #(\d+) run (\S+?): (.*)$")
DUR = re.compile(r"^(\d+)s\b")
PHASES = re.compile(r"Tphases=((?:\w+=\d+\s*)+)")
GROUP = re.compile(r"group commit: (\d+) merges fetch=([\d.]+)s build=([\d.]+)s push=([\d.]+)s(?:.*?requests=(\d+))?")
BUDGET = re.compile(r"^(\d\d):(\d\d):(\d\d) budget \(.*?\): core (\d+), graphql (\d+), queue (\d+), busy (\d+|\?)/(\d+)")
PACE = re.compile(r"^(\d\d):(\d\d):(\d\d) budget pace: (\d+) calls/min, .*slots allowed (\d+)")
FAILED = "worker failed before a decision"


def quantile(values, q):
    """Nearest-rank quantile of a non-empty list (q in 0..1)."""
    ordered = sorted(values)
    rank = max(1, math.ceil(q * len(ordered)))
    return ordered[rank - 1]


class Clock:
    """Turn HH:MM:SS stamps into seconds that keep increasing across midnight."""

    def __init__(self):
        self.day = 0
        self.last = None

    def __call__(self, h, m, s):
        t = int(h) * 3600 + int(m) * 60 + int(s)
        if self.last is not None and t + self.day < self.last - 12 * 3600:
            self.day += 86400
        self.last = t + self.day
        return self.last


def parse_vlog(text):
    """Records: {t, pr, run, seconds, phases, group, ok, rejected, failed_early, errors}."""
    clock = Clock()
    records, current = [], None
    for line in text.splitlines():
        m = HEAD.match(line)
        if m:
            h, mi, s, pr, run, rest = m.groups()
            t = clock(h, mi, s)
            if rest.startswith(FAILED):
                records.append({"t": t, "pr": int(pr), "run": run, "failed_early": True})
                current = None
                continue
            current = {"t": t, "pr": int(pr), "run": run, "seconds": None, "phases": {}, "group": None,
                       "ok": False, "rejected": False, "failed_early": False, "errors": [], "text": rest}
            d = DUR.match(rest)
            if d:
                current["seconds"] = int(d.group(1))
            records.append(current)
        elif current is not None and line.startswith((" ", "\t")):
            stripped = line.strip()
            current["text"] += " " + stripped
            if stripped and not stripped.startswith("Tphases="):
                current["errors"].append(stripped)
    for r in records:
        if r.get("failed_early"):
            continue
        text = r.pop("text")
        p = PHASES.search(text)
        if p:
            prev = 0
            for name, val in re.findall(r"(\w+)=(\d+)", p.group(1)):
                val = int(val)
                r["phases"][name] = r["phases"].get(name, 0) + max(0, val - prev)
                prev = val
        g = GROUP.search(text)
        if g:
            r["group"] = {"merges": int(g.group(1)), "fetch": float(g.group(2)), "build": float(g.group(3)),
                          "push": float(g.group(4)), "requests": int(g.group(5)) if g.group(5) else None}
        r["ok"] = bool(re.search(r"exit 0\b", text)) and "REJECTED" not in text
        r["rejected"] = "REJECTED" in text
    return records


def parse_status(text):
    clock = Clock()
    samples, pace = [], []
    for line in text.splitlines():
        m = BUDGET.match(line)
        if m:
            h, mi, s, core, gql, queue, busy, target = m.groups()
            samples.append({"t": clock(h, mi, s), "core": int(core), "graphql": int(gql), "queue": int(queue),
                            "busy": None if busy == "?" else int(busy), "target": int(target)})
            continue
        m = PACE.match(line)
        if m:
            h, mi, s, burn, allowed = m.groups()
            pace.append({"t": clock(h, mi, s), "burn": int(burn), "allowed": int(allowed)})
    return samples, pace


def summarize(records, samples, pace):
    out = {}
    runs = [r for r in records if not r.get("failed_early")]
    out["runs"] = len(runs)
    out["outcomes"] = {
        "exit 0": sum(r["ok"] for r in runs),
        "rejected": sum(r["rejected"] for r in runs),
        "other exit": sum(1 for r in runs if not r["ok"] and not r["rejected"]),
        # each such line follows a run of its own that is also counted under "other exit"
        "of which retained for retry": sum(1 for r in records if r.get("failed_early")),
    }
    errs = Counter()
    for r in runs:
        if not r["ok"] and not r["rejected"]:
            errs[re.sub(r"\d{3,}", "N", r["errors"][0])[:80] if r["errors"] else "(no detail)"] += 1
    out["failure_causes"] = errs.most_common(8)
    ok_runs = [r for r in runs if r["ok"] and r["seconds"] is not None]
    phase_vals = defaultdict(list)
    for r in ok_runs:
        for k, v in r["phases"].items():
            phase_vals[k].append(v)
    total = sum(sum(v) for v in phase_vals.values()) or 1
    out["phases_ok_runs"] = sorted(
        ({"phase": k, "n": len(v), "p50": quantile(v, 0.5), "p95": quantile(v, 0.95),
          "share": round(100.0 * sum(v) / total, 1)} for k, v in phase_vals.items()),
        key=lambda x: -x["share"])
    secs = [r["seconds"] for r in ok_runs]
    out["run_seconds_ok"] = {"p50": quantile(secs, 0.5), "p95": quantile(secs, 0.95)} if secs else None
    groups = [r for r in runs if r["group"]]
    if groups:
        g = [r["group"] for r in groups]
        out["group_commits"] = {
            "count": len(g),
            "merges_total": sum(x["merges"] for x in g),
            "merges_per_group_p50": quantile([x["merges"] for x in g], 0.5),
            "fetch_p50": quantile([x["fetch"] for x in g], 0.5),
            "build_p50": quantile([x["build"] for x in g], 0.5),
            "push_p50": quantile([x["push"] for x in g], 0.5),
            "push_p95": quantile([x["push"] for x in g], 0.95),
        }
        per_hour = Counter()
        for r in groups:
            per_hour[(r["t"] // 3600) % 24] += r["group"]["merges"]
        out["merges_per_hour"] = [{"hour_utc": h, "merges": n} for h, n in sorted(per_hour.items())]
    else:
        out["group_commits"] = None
        out["merges_per_hour"] = []
    stamps = [r["t"] for r in records]
    out["window"] = [min(stamps), max(stamps)] if stamps else None
    busy = [s for s in samples if s["busy"] is not None]
    if busy:
        buckets = defaultdict(list)
        for s in busy:
            buckets[s["t"] // 600 * 600].append(s["busy"])
        out["busy_slots"] = {
            "target": busy[-1]["target"],
            "p50": quantile([s["busy"] for s in busy], 0.5),
            "min": min(s["busy"] for s in busy),
            "max": max(s["busy"] for s in busy),
            "full_share": round(100.0 * sum(s["busy"] >= s["target"] for s in busy) / len(busy), 1),
            "per_10min": [{"start": k, "min": min(v), "p50": quantile(v, 0.5), "max": max(v)}
                          for k, v in sorted(buckets.items())],
        }
        out["queue"] = {"first": samples[0]["queue"], "last": samples[-1]["queue"]}
    else:
        out["busy_slots"] = None
        out["queue"] = None
    out["slots_allowed"] = sorted({p["allowed"] for p in pace})
    return out


def hms(t):
    t %= 86400
    return "%02d:%02d:%02d" % (t // 3600, t % 3600 // 60, t % 60)


def render(s):
    lines = []
    if s["window"]:
        lines.append("window %s - %s UTC, %d verdict runs" % (hms(s["window"][0]), hms(s["window"][1]), s["runs"]))
    lines.append("outcomes: " + ", ".join("%s %d" % kv for kv in s["outcomes"].items()))
    if s["failure_causes"]:
        lines.append("failure causes (non-zero exit, not REJECTED):")
        lines += ["  %4d  %s" % (n, c) for c, n in s["failure_causes"]]
    if s["phases_ok_runs"]:
        lines.append("phases of exit-0 runs (seconds):     n    p50    p95  share")
        lines += ["  %-30s %5d %6d %6d %5.1f%%" % (p["phase"], p["n"], p["p50"], p["p95"], p["share"])
                  for p in s["phases_ok_runs"]]
    if s["run_seconds_ok"]:
        lines.append("exit-0 run seconds: p50 %d, p95 %d" % (s["run_seconds_ok"]["p50"], s["run_seconds_ok"]["p95"]))
    g = s["group_commits"]
    if g:
        lines.append("group commits: %d, %d merges, %s merges/group p50; fetch p50 %.1fs, build p50 %.1fs, "
                     "push p50 %.1fs (p95 %.1fs)" % (g["count"], g["merges_total"], g["merges_per_group_p50"],
                                                       g["fetch_p50"], g["build_p50"], g["push_p50"], g["push_p95"]))
    if s["merges_per_hour"]:
        lines.append("merges per hour (from group commits): " +
                     ", ".join("%02d UTC %d" % (x["hour_utc"], x["merges"]) for x in s["merges_per_hour"]))
    b = s["busy_slots"]
    if b:
        lines.append("busy slots: p50 %d of %d (min %d, max %d), full in %.1f%% of samples"
                     % (b["p50"], b["target"], b["min"], b["max"], b["full_share"]))
        lines += ["  %s  min %d  p50 %d  max %d" % (hms(x["start"]), x["min"], x["p50"], x["max"])
                  for x in b["per_10min"]]
    if s["queue"]:
        lines.append("queue: %d -> %d" % (s["queue"]["first"], s["queue"]["last"]))
    if s["slots_allowed"]:
        lines.append("slots allowed (budget pace): " + ", ".join(map(str, s["slots_allowed"])))
    return "\n".join(lines)


def read_ref(ref, name):
    return subprocess.run(["git", "show", "%s:%s" % (ref, name)], capture_output=True, text=True).stdout


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--ref", help="read vlog.txt and status.txt from this git ref (e.g. origin/merger-state)")
    ap.add_argument("--vlog", help="path to vlog.txt")
    ap.add_argument("--status", help="path to status.txt or merger_out.txt")
    ap.add_argument("--json", action="store_true", help="print JSON instead of text")
    a = ap.parse_args(argv)
    if not (a.ref or a.vlog or a.status):
        ap.error("give --ref or --vlog/--status")
    vlog = open(a.vlog).read() if a.vlog else (read_ref(a.ref, "vlog.txt") if a.ref else "")
    status = open(a.status).read() if a.status else (read_ref(a.ref, "status.txt") if a.ref else "")
    samples, pace = parse_status(status)
    s = summarize(parse_vlog(vlog), samples, pace)
    print(json.dumps(s, indent=1) if a.json else render(s))
    return 0


if __name__ == "__main__":
    sys.exit(main())
