import contextlib
import importlib.util
import io
import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import Mock


tool = Path(__file__).resolve().parents[1] / "tools/pending_index.py"
spec = importlib.util.spec_from_file_location("pending_index", tool)
index = importlib.util.module_from_spec(spec)
spec.loader.exec_module(index)
NOW = 1795934400


def pr(n, *, at=NOW, state="OPEN", by="solver", kind="User", labels=(), more=False):
    return {"number": n, "fullDatabaseId": 5000000000+n, "state": state, "title": f"proof: p-{n}", "createdAt": index.utc(NOW - 300),
            "updatedAt": index.utc(at), "headRefOid": f"{n:040x}", "author": {"login": by, "__typename": kind} if by else None,
            "labels": {"nodes": [{"name": name} for name in labels], "pageInfo": {"hasNextPage": more}}}


def page(nodes, after=None):
    return {"nodes": nodes, "pageInfo": {"hasNextPage": after is not None, "endCursor": after}}


class Pages:
    def __init__(self, *expected):
        self.expected = list(expected)
        self.label_reads = []

    def page(self, full, after):
        want, cursor, reply = self.expected.pop(0)
        if (want, cursor) != (full, after):
            raise AssertionError((want, cursor, full, after))
        if isinstance(reply, Exception):
            raise reply
        return reply

    def review_label(self, number):
        self.label_reads.append(number)
        return True


class PendingIndexTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.db_path = Path(self.temp.name) / "cache"
        self.output = Path(self.temp.name) / "open_all.jsonl"
        self.db = index.open_index(self.db_path, "example/test")

    def tearDown(self):
        self.db.close()

    def rows(self):
        index.write_rows(self.db, self.output)
        return [json.loads(s) for s in self.output.read_text().splitlines()]

    def test_resume_and_catch_up(self):
        api = Pages((True, None, page([pr(1), pr(2), pr(3)], "p2")),
                    (True, "p2", index.Deferred("budget reserved")))
        with self.assertRaises(index.Deferred):
            index.refresh(self.db, api, NOW)
        self.assertIsNone(index.meta(self.db, "watermark"))
        self.assertEqual(self.rows(), [])
        self.db.close()
        self.db = index.open_index(self.db_path, "example/test")
        api = Pages((True, "p2", page([pr(4, by=None)])),
                    (False, None, page([pr(2, at=NOW+10, state="MERGED"), pr(5, at=NOW+5, kind="Bot", more=True)])))
        index.refresh(self.db, api, NOW+15)
        self.assertFalse(api.expected)
        self.assertEqual(api.label_reads, [5])
        rows = self.rows()
        self.assertEqual([r["number"] for r in rows], [5, 4, 3, 1])
        self.assertEqual(rows[0]["by"], "solver[bot]")
        self.assertEqual(rows[0]["head"], f"{5:040x}")
        self.assertTrue(rows[0]["review"])
        self.assertIsNone(rows[1]["by"])

    def test_changes_at_the_boundary_and_failed_window(self):
        index.refresh(self.db, Pages((True, None, page([pr(1), pr(2)])), (False, None, page([]))), NOW)
        original = self.rows()
        changes = [pr(3, at=NOW-120, by="helper[bot]", kind="Bot", labels=["needs-human-review"], more=True)]
        api = Pages((False, None, page(changes, "p2")), (False, "p2", index.Deferred("503")))
        with self.assertRaises(index.Deferred):
            index.refresh(self.db, api, NOW+900)
        self.assertEqual(index.meta(self.db, "watermark"), str(NOW))
        self.assertEqual(self.rows(), original)

        updated = dict(pr(1, at=NOW-120), title="revised title")
        api = Pages((False, None, page(changes,"p2")),
                    (False, "p2", page([updated, pr(2, at=NOW-120, state="CLOSED"), pr(7, at=NOW-121)], "older")))
        index.refresh(self.db, api, NOW+900)
        self.assertFalse(api.expected)
        self.assertFalse(api.label_reads)
        rows = self.rows()
        self.assertEqual([r["number"] for r in rows], [3, 1])
        self.assertEqual(rows[0]["by"], "helper[bot]")
        self.assertEqual(rows[1]["title"], "revised title")

        api = Pages((False, None, page([pr(2, at=NOW+900), pr(3, at=NOW+900, state="MERGED")])))
        index.refresh(self.db, api, NOW+1800)
        self.assertEqual([r["number"] for r in self.rows()], [2, 1])

    def test_periodic_census_keeps_the_live_feed_during_reconciliation(self):
        index.refresh(self.db, Pages((True, None, page([pr(1), pr(99)])), (False, None, page([]))), NOW)
        later = NOW + 4*3600
        api = Pages((False, None, page([pr(2, at=later)])),
                    (True, None, page([pr(2), pr(1)], "p2")),
                    (True, "p2", index.Deferred("paused")))
        with contextlib.redirect_stderr(io.StringIO()):
            index.refresh(self.db, api, later)
        self.assertEqual([r["number"] for r in self.rows()], [99, 2, 1])
        api = Pages((False, None, page([pr(3, at=later+30)])),
                    (True, "p2", page([])),
                    (False, None, page([pr(3, at=later+30)])))
        index.refresh(self.db, api, later+60)
        self.assertEqual([r["number"] for r in self.rows()], [3, 2, 1])
        self.assertFalse(api.expected)

    def test_simultaneous_openings_keep_github_order(self):
        first = dict(pr(1), fullDatabaseId=5000000002)
        second = dict(pr(2), fullDatabaseId=5000000001)
        index.refresh(self.db, Pages((True, None, page([first, second])), (False, None, page([]))), NOW)
        self.assertEqual([r["number"] for r in self.rows()], [1, 2])

    def test_unfinished_cursor_does_not_advance(self):
        index.refresh(self.db, Pages((True, None, page([pr(1)])), (False, None, page([]))), NOW)
        for malformed in (page([], "more"), {"nodes":[pr(2)],"pageInfo":{"hasNextPage":True,"endCursor":None}}):
            with self.assertRaises(ValueError):
                index.refresh(self.db, Pages((False, None, malformed)), NOW+900)
            self.assertEqual(self.rows()[0]["number"],1)
            self.assertEqual(index.meta(self.db,"watermark"),str(NOW))

    def test_nonstandard_titles_follow_verified_single_file_revisions(self):
        rows = [dict(pr(n), id=str(n), baseRefName="main", title="A new submission") for n in range(1, 12)]
        rows[0]["title"] = "Proof: problem-1"
        rows[1]["baseRefName"] = "other"
        index.refresh(self.db, Pages((True, None, page(rows)), (False, None, page([]))), NOW)
        api = Mock(remaining=1000)
        def files(node_ids):
            reply = []
            for node in node_ids:
                row = rows[int(node)-1]
                path = "statements/id.lean" if node == "4" else "proofs/id.lean"
                if node == "6":
                    path = "notes/id.lean"
                change = "MODIFIED" if node in ("3", "4") else "ADDED"
                if node == "9":
                    change = "DELETED"
                reply.append(dict(row, headRefOid="0"*40 if node == "8" else row["headRefOid"],
                                  baseRefName="other" if node == "10" else row["baseRefName"],
                                  state="CLOSED" if node == "11" else row["state"],
                                  changedFiles=2 if node == "5" else 1,
                                  files={"nodes": [{"path":path, "changeType":change}]}))
            return reply
        api.files.side_effect = files
        with unittest.mock.patch.object(index.time, "time", return_value=NOW):
            index.refresh_file_titles(self.db, api)
        self.assertEqual(set(api.files.call_args.args[0]), {str(n) for n in range(3, 12)})
        self.assertEqual([r["number"] for r in self.rows() if r["title"] == "id"], [7,3])
        observed = {r["number"]: r["matchEvidence"] for r in self.rows() if "matchEvidence" in r}
        self.assertEqual(set(observed), {3, 4, 7})
        for n, evidence in observed.items():
            self.assertEqual(evidence, {"path": "statements/id.lean" if n == 4 else "proofs/id.lean",
                                        "head": rows[n-1]["headRefOid"], "base": "main",
                                        "repository": "example/test", "observedAt": index.utc(NOW)})
        api.files.reset_mock()
        index.refresh_file_titles(self.db, api)
        self.assertEqual(set(api.files.call_args.args[0]), {"8", "10", "11"})
        self.assertEqual(observed, {r["number"]: r["matchEvidence"] for r in self.rows() if "matchEvidence" in r})

        # Edit the title on one head, revise another and close a third. A stale
        # cached path or an unavailable GitHub lookup must never overwrite these.
        changes = [dict(rows[2], title="proof: renamed"), dict(rows[6], headRefOid="a"*40), dict(rows[3], state="CLOSED")]
        index.refresh(self.db, Pages((False, None, page(changes))), NOW+10)
        api.remaining = 119
        api.files.reset_mock()
        index.refresh_file_titles(self.db, api)
        api.files.assert_not_called()
        api.remaining = 1000
        api.files.side_effect = index.Deferred("file lookup unavailable")
        with contextlib.redirect_stderr(io.StringIO()):
            index.refresh_file_titles(self.db, api)
        published = {r["number"]: r["title"] for r in self.rows()}
        self.assertNotIn(4, published)
        self.assertEqual(published[3], "proof: renamed")
        self.assertEqual(published[7], "A new submission")
        self.assertFalse(any("matchEvidence" in r for r in self.rows()))

    def test_same_head_retarget_does_not_revive_path_evidence(self):
        row = dict(pr(1), id="PR_1", baseRefName="main", title="Working on a reduction")
        index.refresh(self.db, Pages((True, None, page([row])), (False, None, page([]))), NOW)
        api = Mock(remaining=1000)
        api.files.return_value = [dict(row, changedFiles=1, files={"nodes": [
            {"path": "reductions/p-1.lean", "changeType": "ADDED"}]})]
        index.refresh_file_titles(self.db, api)
        self.assertEqual(self.rows()[0]["matchEvidence"]["path"], "reductions/p-1.lean")
        api.remaining = 0
        for base in ("other", "main"):
            index.refresh(self.db, Pages((False, None, page([dict(row, baseRefName=base)]))), NOW+1)
            index.refresh_file_titles(self.db, api)
            self.assertNotIn("matchEvidence", self.rows()[0])
        api.files.assert_called_once_with(["PR_1"])

    def test_legacy_file_title_never_acquires_unobserved_evidence(self):
        row = dict(pr(1), id="PR_1", baseRefName="main", title="A new submission")
        index.refresh(self.db, Pages((True, None, page([row])), (False, None, page([]))), NOW)
        with self.db:
            self.db.execute("DROP TABLE file_titles")
            self.db.execute("CREATE TABLE file_titles(pr INTEGER PRIMARY KEY, head TEXT NOT NULL, problem TEXT)")
            self.db.execute("INSERT INTO file_titles VALUES(?,?,?)", (1, row["headRefOid"], "id"))
        self.db.close()
        self.db = index.open_index(self.db_path, "example/test")
        api = Mock(remaining=1000)
        index.refresh_file_titles(self.db, api)
        api.files.assert_not_called()
        self.assertEqual(self.rows()[0]["title"], "id")
        self.assertNotIn("matchEvidence", self.rows()[0])

    def test_multi_file_pull_requests_list_their_submission_files(self):
        titles = {1: "[batch] 4 files: a, b, c, d", 2: "A new submission", 3: "[batch] 2 files: notes", 4: "[batch] 150 files"}
        rows = [dict(pr(n), id=str(n), baseRefName="main", title=title) for n, title in titles.items()]
        index.refresh(self.db, Pages((True, None, page(rows)), (False, None, page([]))), NOW)
        listing = {
            "1": [("proofs/a.lean", "ADDED"), ("statements/b.lean", "ADDED"), ("notes/x.md", "ADDED"),
                  ("proofs/c.lean", "MODIFIED"), ("statements/d.lean", "MODIFIED"), ("tools/oma.sh", "MODIFIED")],
            "2": [("proofs/single.lean", "ADDED")],
            "3": [("README.md", "MODIFIED"), ("proofs/gone.lean", "REMOVED")],
            # More than 100 changed files: the first 100 are listed.
            "4": [(f"proofs/many-{i}.lean", "ADDED") for i in range(100)],
        }
        changed = {"1": 6, "2": 1, "3": 2, "4": 150}

        def files(node_ids):
            return [dict(rows[int(node)-1], changedFiles=changed[node],
                         files={"nodes": [{"path": path, "changeType": kind} for path, kind in listing[node]]})
                    for node in node_ids]
        api = Mock(remaining=1000)
        api.files.side_effect = files
        index.refresh_file_titles(self.db, api)
        published = {r["number"]: r for r in self.rows()}
        self.assertEqual(published[1]["files"], ["proofs/a.lean", "statements/b.lean", "proofs/c.lean"])
        self.assertEqual(published[1]["title"], titles[1])
        self.assertNotIn("matchEvidence", published[1])
        self.assertEqual(published[2]["matchEvidence"]["path"], "proofs/single.lean")
        # A single file still renames the row as before and lists no files.
        self.assertEqual(published[2]["title"], "single")
        self.assertNotIn("files", published[2])
        self.assertNotIn("files", published[3])
        self.assertEqual(published[3]["title"], titles[3])
        self.assertEqual(len(published[4]["files"]), 100)
        api.files.reset_mock()
        index.refresh_file_titles(self.db, api)
        api.files.assert_not_called()

        # A new head drops the old files until it is read; a closed pull request drops them for good.
        index.refresh(self.db, Pages((False, None, page([dict(rows[0], headRefOid="a"*40), dict(rows[3], state="CLOSED")]))), NOW+10)
        api.files.side_effect = index.Deferred("file lookup unavailable")
        with contextlib.redirect_stderr(io.StringIO()):
            index.refresh_file_titles(self.db, api)
        published = {r["number"]: r for r in self.rows()}
        self.assertNotIn(4, published)
        self.assertNotIn("files", published[1])
        self.assertEqual(self.db.execute("SELECT pr FROM file_lists ORDER BY pr").fetchall(), [(1,), (3,)])

    def test_only_batch_titles_publish_their_files(self):
        # Only a batch is checked file by file, so another multi-file pull request must not hold its files.
        row = dict(pr(1), id="1", baseRefName="main", title="[infra] refresh catalogue")
        index.refresh(self.db, Pages((True, None, page([row])), (False, None, page([]))), NOW)
        api = Mock(remaining=1000)
        api.files.side_effect = lambda nodes: [dict(row, changedFiles=2, files={"nodes": [
            {"path": "README.md", "changeType": "MODIFIED"}, {"path": "proofs/target.lean", "changeType": "MODIFIED"}]})]
        index.refresh_file_titles(self.db, api)
        self.assertNotIn("files", self.rows()[0])
        # A rename takes effect at once, in either direction, from the list already read.
        api.files.reset_mock()
        for title, listed in (("[Batch] 1 file: target", True), ("A new submission", False), ("  [BATCH] again", True)):
            index.refresh(self.db, Pages((False, None, page([dict(row, title=title)]))), NOW+10)
            index.refresh_file_titles(self.db, api)
            published = self.rows()[0]
            self.assertEqual(published.get("files"), ["proofs/target.lean"] if listed else None, title)
            self.assertEqual(published["title"], title)
        api.files.assert_not_called()

    def test_an_index_without_file_lists_looks_up_unresolved_titles_again(self):
        self.db.execute("DROP TABLE file_lists")
        self.db.executemany("INSERT INTO file_titles(pr,head,problem) VALUES (?,?,?)", [(1, "a"*40, None), (2, "b"*40, "id")])
        self.db.commit()
        self.db.close()
        self.db = index.open_index(self.db_path, "example/test")
        self.assertEqual(self.db.execute("SELECT pr FROM file_titles").fetchall(), [(2,)])
        self.db.execute("INSERT INTO file_titles(pr,head,problem) VALUES (3, ?, NULL)", ("c"*40,))
        self.db.commit()
        self.db.close()
        self.db = index.open_index(self.db_path, "example/test")
        self.assertEqual(self.db.execute("SELECT pr FROM file_titles ORDER BY pr").fetchall(), [(2,), (3,)])

    def test_review_label_reads_the_issue_not_the_pull_request(self):
        # pulls/<n> would make GitHub compute the pull request's mergeability (a test merge): the issue's labels instead
        api = index.GitHub("example/test", Path(self.temp.name))
        calls = []

        def run(cmd, **_):
            calls.append(cmd[4:])
            return Mock(returncode=0, stdout=self.reply, stderr="")
        with unittest.mock.patch.object(index.subprocess, "run", side_effect=run):
            self.reply = "false\ntrue\n"
            self.assertIs(api.review_label(9), True)
            self.reply = "false\n"
            self.assertIs(api.review_label(9), False)
            for reply in ("", "false\n{}\n"):
                self.reply = reply
                with self.assertRaises(index.Deferred):
                    api.review_label(9)
        self.assertEqual(calls[0][:3], ["api", "repos/example/test/issues/9/labels?per_page=100", "--paginate"])
        self.assertFalse(any("pulls/" in arg for call in calls for arg in call))


if __name__ == "__main__":
    unittest.main()
