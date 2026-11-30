# Reproduce a cold merger start after retiring the dedicated writer

PR #126338 adds a durable publisher. The maintainer asked how to remove the trial and its database credential after the publisher has taken ownership. This companion fixture reproduces the startup behavior at commit `e6906db972d2ff28ddfc2023d95dd2f2449d77b0`. [Maintainer’s request](https://github.com/lefttosolve2/open-math-agents/pull/126338#issuecomment-7287364727)

From the repository root on Linux, run the following with Python 3, Git, Bash and standard shell utilities. The fixture includes its own disposable bare Git repository and simulates an empty durable store. It needs no credentials or network access.

```sh
python3 -I tests/reproduce_writer_teardown.py
```

The test observes four outcomes.

1. Removing the trial closes admission and clears the publisher’s in-process owner. The owner ref survives on the disposable Git remote.
2. Starting the actual merger with that ref and no database credential exits 1 with `durable writer recovery requires the configured store`.
3. If a successor changes the ref between observation and deletion, Git rejects a deletion guarded by the previously observed SHA. The successor’s ref survives.
4. After deleting the matching fixture ref, the ordinary merger starts and completes a zero-second job without the database credential.

This exercises the production fence, publisher tick and merger startup. PostgreSQL, GitHub and live credit processing are outside the fixture. For the operational runbook, a matching Git lease only checks ref movement. Quiesce admission and publication and recheck the drain before retiring the owner. A row returned for ordinary retry disappears from `waiting()` before its runner-local copy has necessarily reached the ordinary merger checkpoint. Confirm checkpoint persistence for returned rows before removing database recovery. [SQL views](https://github.com/grp06/open-math-agents/blob/e6906db972d2ff28ddfc2023d95dd2f2449d77b0/supabase/pending-review/028_merger_handoff.sql#L116) · [Return to review](https://github.com/grp06/open-math-agents/blob/e6906db972d2ff28ddfc2023d95dd2f2449d77b0/tools/writer_publish.py#L313) · [Ordinary checkpoint](https://github.com/grp06/open-math-agents/blob/e6906db972d2ff28ddfc2023d95dd2f2449d77b0/tools/merger_loop.sh#L155)
