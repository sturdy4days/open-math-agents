# Left to Solve merger throughput on December 2, 2026

From 14:00 through 15:59 UTC, **729 PR merge commits reached main**. The first hour added 321 mathematical Lean files and the second added 354, for **675 new files over two complete hours**. Over those same hours the merger’s group summaries reported 694 merges. These figures answer different questions about the same period. [First-hour main comparison](https://github.com/lefttosolve2/open-math-agents/compare/d22ee5fc2210e01bc75e46df48a8c49e60950a4c...3ac77bb249e06c37d5b6703169fb122db875ff5f) · [Second-hour main comparison](https://github.com/lefttosolve2/open-math-agents/compare/3ac77bb249e06c37d5b6703169fb122db875ff5f...925c878cbb4b9916f5b942aca3ea91d20b0d9f8b)

| Metric | 14:00–14:59 UTC | 15:00–15:59 UTC |
| --- | ---: | ---: |
| PR merge commits published on main | 365 | 364 |
| Group-commit records in the merger log | 9 | 9 |
| Merges reported by those group commits | 342 | 352 |
| Distinct PRs with an explicit successful “merged by git” worker record | 351 | 352 |
| Verdict runs reported by the offline tool | 515 | 473 |
| New mathematical Lean files | 321 | 354 |
| New statements / reductions / proofs | 165 / 99 / 57 | 182 / 101 / 71 |
| Existing mathematical Lean files modified, all under proofs | 82 | 68 |
| Merge-phase median / p95, in seconds | 214 / 470 | 344 / 567 |
| Entire successful run median / p95, in seconds | 269 / 517 | 414 / 704 |

Across the two hours, the 703 successful runs that reported the merge phase spent a median **276 seconds** and a 95th percentile **566 seconds** in that phase. It accounted for 75.0% of all measured successful-run phase time. The corresponding median and p95 for total successful-run duration were 290 and 674 seconds. For 18 group records, the median group size was 41 and the median and p95 push durations were 39.1 and 109.4 seconds. These are pooled nearest-rank observations from the submitted offline tool. [Maintainer’s request](https://github.com/lefttosolve2/open-math-agents/issues/161084#issuecomment-7285222541) · [Offline tool PR](https://github.com/lefttosolve2/open-math-agents/pull/162125) · [All phase results](evidence/stats-combined.json)

## Coverage and counting

Seven public 400-line verdict-log snapshots join into a continuous stream from 13:46:11 to 16:12:21 UTC. At the six joins, the end of one file matched the start of the next across 23, 35, 117, 141, 82 and 37 consecutive lines. Each shared section was kept once. Timestamps never moved backwards, and the replay retained multiline records. The two reported hours use half-open UTC intervals. The earlier partial-hour example from 16:03–16:32 is outside both intervals. [First snapshot](https://github.com/lefttosolve2/open-math-agents/blob/efaa15df83e622063fb111197165d3762616097f/vlog.txt) · [Last snapshot](https://github.com/lefttosolve2/open-math-agents/blob/7ac7228517490e96ae5f908ed730339bf52da1d6/vlog.txt) · [Seven source revisions and join counts](evidence/joined.json)

GitHub’s public main-branch push activity identifies the tree at each hour boundary. In each case, the final push before the boundary and the first push afterwards agree on the SHA. I followed the first-parent history between those trees. Every counted PR has a unique PR number in the commit title and two parents. Each hour also contained two watchdog restart commits. Comparing the trees counts each added or modified path once per hour under statements, reductions and proofs. Every counted mathematical path had a Lean extension. The tree comparisons also contain a modified workflow marker outside those directories. [Boundary audit](evidence/main-trees.json)

For a project-wide PR-throughput baseline, use the main-branch counts. For grouped-writer performance, use the group records and phase timings. Worker records are dated when the run reports completion, and grouped-writer records have their own timestamps. The two observed hours support comparisons with other complete windows under a documented worker cap. The occupancy measurement in the initial report covers a shorter sampled interval.
