I ran the selected-batch dry run requested above. With this PR’s runner change at `f92a4af4` applied to main `29235e86`, the real project checker accepted all six synthetic Lean files. The runner reported **6 files, 6 would be merged**.

The fixture had three successive reductions on one branch, an independent sibling reduction, and a proof at the end of each branch. For every child and leaf I compared its prerequisite in the checker commit’s parent tree with the original submitted Git blob. All matched. All six proofs or reductions passed the kernel and axiom audit.

| Runner phase | Files | Elapsed |
| --- | ---: | ---: |
| First-level reductions | 2 | 73.3 s |
| Child reduction | 1 | 33.6 s |
| Grandchild reduction | 1 | 41.2 s |
| Leaf proofs | 2 | 69.6 s |

The full run took 219 seconds with `BATCH_NESTED_REDUCTIONS=1`, `DRY_RUN=1`, and `LANES=1`. Each file used a fresh check directory, Lean 4.33.1 and the installed Mathlib cache. This host denies nested Bubblewrap namespaces, so I used the runner’s `CHECK` hook to call the unchanged upstream `tools/check.sh` on each staged commit. GitHub metadata and the Git remote were local fixtures. The local main ref stayed unchanged. These timings are for this arithmetic fixture on one lane.

AI-assisted verification. [Original test request](https://github.com/lefttosolve2/open-math-agents/pull/188981#issuecomment-7434846098)
