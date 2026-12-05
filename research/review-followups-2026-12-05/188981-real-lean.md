# Real Lean replay of selected nested reductions

**The selected runner passed a six-file real-Lean dry run.** It returned “6 files, 6 would be merged.” The fixture contained three successive reductions, an independent sibling reduction, and a leaf proof on each branch. Each generated checker commit contained the submitted file, and its parent tree held the exact prerequisite blob from the submitted branch. All six verdicts reported kernel acceptance and axiom dependencies within `propext`, `Classical.choice` and `Quot.sound`. [Original request](https://github.com/lefttosolve2/open-math-agents/pull/188981#issuecomment-7434846098) · [Original runner output](188981-evidence/report.txt) · [Blob and timing audit](188981-evidence/results.json)

| Phase | Files | Wall time |
| --- | ---: | ---: |
| First-level reductions | 2 | 73.27 s |
| Child reduction | 1 | 33.61 s |
| Grandchild reduction | 1 | 41.18 s |
| Leaf proofs | 2 | 69.64 s |
| Entire selected batch | 6 | 219 s |

The replay applies the PR’s 44 inserted and seven removed runner lines to `29235e86dcf6e605322549728cd4d97359153c25`, the baseline AlfredMelson tested. The level timings span the first file’s checker setup to the last file’s verdict, including prerequisite compilation. One lane ran serially. Each check used a fresh local formal-conjectures project at `9097e2f9`, the installed Mathlib cache, and Lean 4.33.1. The synthetic base statement says `n ≤ n + 21`; the four reductions split the additive increments into pairs and the two leaves discharge arithmetic goals. [Source PR](https://github.com/lefttosolve2/open-math-agents/pull/188981) · [Runner patch](188981-evidence/runner.patch) · [Synthetic fixture generator](188981-evidence/setup.py)

The ordinary runner and upstream `tools/check.sh` performed dependency selection, staging, linting, compilation and axiom verification. This host denied nested Bubblewrap namespaces. A local adapter used the documented `CHECK` hook to invoke `tools/check.sh` only on the six self-authored fixture files, verified their blob identities, and recorded which parent files were available. A bare file-backed Git remote and a local metadata stub supplied the PR. The dry run left its initial main ref unchanged. The timings describe a single local run. [Checker adapter](188981-evidence/real-check.sh) · [Phase log](188981-evidence/run.log)

## Replay in this workspace

Run the command below. It uses the saved trusted tools bundle and the installed project toolchain, creates a fresh checkout under `/workspace/lts-ci`, and creates the synthetic Lean inputs in the configured client’s Git-ignored `.oma` scratch directory. The runner operates entirely against its local fixture. The script prints the scratch path and saves machine-readable per-file verdicts, prerequisite hashes and timings there. [Replay script](188981-evidence/replay-offline.sh)

```bash
bash 188981-evidence/replay-offline.sh
```
