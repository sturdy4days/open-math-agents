"""tools/merger_stats.py parses the merger's vlog.txt and status.txt (#161084)."""
import os
import subprocess
import sys
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "tools"))
import merger_stats as ms  # noqa: E402

VLOG = """\
23:59:50 #10 run 100.1: 120s  Tphases=pr=0 refs=6 decide=7 lint=7 premerge=8 merged=110 end=120exit 0
23:59:58 #11 run b11-abc.3: 8s  Tphases=pr=0 end=8exit 1
    gh: Server Error (HTTP 502)
    Tphases=pr=0 end=8
23:59:58 #11 run b11-abc.3: worker failed before a decision, retained for retry
00:00:05 #12 run 120.1: 40s group commit: 2 merges fetch=20.5s build=1.0s push=15.0s builder=group slot=3 requests=2 Tphases=pr=0 refs=4 decide=5 premerge=6 merged=36 end=40exit 0
00:00:09 #13 run 130.1: 9s  Tphases=pr=0 refs=5 decide=6 lint=9 end=9 REJECTED lint: bad
00:00:20 #14 run 140.1: 3s
    unexpected end of JSON input
    Tphases=pr=0 end=3
"""
STATUS = """\
23:59:00 budget (App token, limit 15000): core 14000, graphql 9900, queue 300, busy 16/54
23:59:15 budget pace: 70 calls/min, 30 min to reset, slots allowed 16
00:01:00 budget (App token, limit 15000): core 13900, graphql 9890, queue 290, busy 54/54
00:01:00 review disk: 34000 MB free, checkout budget 54
00:01:15 budget pace: 80 calls/min, 29 min to reset, slots allowed 54
"""


class MergerStats(unittest.TestCase):
    def setUp(self):
        self.recs = ms.parse_vlog(VLOG)
        self.samples, self.pace = ms.parse_status(STATUS)
        self.s = ms.summarize(self.recs, self.samples, self.pace)

    def test_nearest_rank_percentiles(self):
        samples = list(range(1, 13))
        for quantile, expected in [(0, 1), (0.5, 6), (0.95, 12), (1, 12)]:
            with self.subTest(quantile=quantile):
                self.assertEqual(ms.quantile(samples, quantile), expected)

    def test_outcomes(self):
        self.assertEqual(self.s["runs"], 5)
        self.assertEqual(self.s["outcomes"], {"exit 0": 2, "rejected": 1, "other exit": 2,
                                              "of which retained for retry": 1})

    def test_failure_causes_use_continuation_lines(self):
        causes = dict(self.s["failure_causes"])
        self.assertEqual(causes.get("gh: Server Error (HTTP N)"), 1)
        self.assertEqual(causes.get("unexpected end of JSON input"), 1)

    def test_phase_deltas(self):
        r = self.recs[0]
        self.assertEqual(r["phases"], {"pr": 0, "refs": 6, "decide": 1, "lint": 0, "premerge": 1, "merged": 102,
                                       "end": 10})
        merged = next(p for p in self.s["phases_ok_runs"] if p["phase"] == "merged")
        self.assertEqual((merged["n"], merged["p50"]), (2, 30))  # 102 and 30, nearest-rank p50 of two -> lower
        self.assertEqual(self.s["phases_ok_runs"][0]["phase"], "merged")  # largest share first

    def test_group_commits_and_hours_across_midnight(self):
        g = self.s["group_commits"]
        self.assertEqual((g["count"], g["merges_total"], g["push_p50"]), (1, 2, 15.0))
        self.assertEqual(self.s["merges_per_hour"], [{"hour_utc": 0, "merges": 2}])
        self.assertLess(self.s["window"][0], self.s["window"][1])  # 23:59:50 before 00:00:20 the next day

    def test_busy_slots_queue_and_pace(self):
        b = self.s["busy_slots"]
        self.assertEqual((b["min"], b["max"], b["target"], b["full_share"]), (16, 54, 54, 50.0))
        self.assertEqual(self.s["queue"], {"first": 300, "last": 290})
        self.assertEqual(self.s["slots_allowed"], [16, 54])

    def test_empty_input(self):
        s = ms.summarize(ms.parse_vlog(""), [], [])
        self.assertEqual(s["runs"], 0)
        self.assertIsNone(s["group_commits"])
        self.assertIsNone(s["busy_slots"])
        ms.render(s)  # must not raise

    def test_cli_text_and_json(self):
        tmp = os.path.join(os.path.dirname(os.path.abspath(__file__)), ".merger_stats_tmp")
        os.makedirs(tmp, exist_ok=True)
        v, st = os.path.join(tmp, "vlog.txt"), os.path.join(tmp, "status.txt")
        open(v, "w").write(VLOG)
        open(st, "w").write(STATUS)
        try:
            out = subprocess.run([sys.executable, "-I", os.path.join(ROOT, "tools", "merger_stats.py"),
                                  "--vlog", v, "--status", st], capture_output=True, text=True, check=True).stdout
            self.assertIn("phases of exit-0 runs", out)
            self.assertIn("busy slots: p50", out)
            js = subprocess.run([sys.executable, "-I", os.path.join(ROOT, "tools", "merger_stats.py"),
                                 "--vlog", v, "--status", st, "--json"], capture_output=True, text=True,
                                check=True).stdout
            import json
            self.assertEqual(json.loads(js)["runs"], 5)
        finally:
            for f in (v, st):
                os.remove(f)
            os.rmdir(tmp)


if __name__ == "__main__":
    unittest.main()
