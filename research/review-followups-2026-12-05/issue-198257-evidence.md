# Desk reassignment of paths in open batches

On December 5, contributor Herteby reported that the desk reissued work that had already been filed. Two A279144 leaves were present in two public batches. The same report mentions an A154404 lease after an earlier submission, and a separate A089705 single-file PR older than the 36-hour window. The latter has a different cause. [Issue and exact examples](https://github.com/lefttosolve2/open-math-agents/issues/198257)

## What upstream and the existing patches do

- At upstream main `72b0f97d`, the GitHub index queried `files(first:1)`, and the publisher filled each pending item’s problem id from the PR title. The desk code explicitly describes the resulting gap for batch titles. Its separate submission-event cache lasts six hours. [File query](https://github.com/lefttosolve2/open-math-agents/blob/72b0f97d0723ed9afd3ead352e4435c33091d7d7/tools/pending_index.py#L62) · [Publisher](https://github.com/lefttosolve2/open-math-agents/blob/72b0f97d0723ed9afd3ead352e4435c33091d7d7/tools/merger_loop.sh#L687) · [Desk](https://github.com/lefttosolve2/open-math-agents/blob/72b0f97d0723ed9afd3ead352e4435c33091d7d7/app/api/desk/next/route.ts#L94) · [Cache](https://github.com/lefttosolve2/open-math-agents/blob/72b0f97d0723ed9afd3ead352e4435c33091d7d7/lib/pendingprs.ts#L17)
- tugayabdulla’s open #185733 queries actual changed paths, caches them by PR head and emits an item for each qualifying file before the site stores the pending list. The 36-hour cutoff and rejection filter apply before expansion. Its publisher fixture covers a batch, an individual PR and a rejected batch. The author’s subsequent commit checks the current batch title before publishing the paths. GitHub’s upstream PR API still pointed to `40173909` while the author’s branch pointed to `f2ab2217`. [PR](https://github.com/lefttosolve2/open-math-agents/pull/185733) · [Publisher code](https://github.com/tugayabdulla/open-math-agents/blob/f2ab22172360096a02d55e1ab9c3751c3117ccb2/tools/merger_loop.sh#L683) · [Author’s batch-only fix](https://github.com/tugayabdulla/open-math-agents/commit/f2ab22172360096a02d55e1ab9c3751c3117ccb2)
- The existing sturdy4days follow-up `ba870e0c` extends that implementation to 101–200 changed files. #188805 separately exposes `evidence=1` to distinguish verified paths from title hints, with snapshot coverage and the PR revision. It complements the publisher. [Complete-batch extension](https://github.com/sturdy4days/open-math-agents/commit/ba870e0c986bb16fbf243767759e14c1a9b65409) · [Discovery PR](https://github.com/lefttosolve2/open-math-agents/pull/188805)

## Read-only replay

I retrieved the two PR heads and their complete changed-file lists. I converted GitHub REST’s file names and change types to the indexer’s normal GraphQL row format and ran its actual refresh, SQLite cache and row writer against a temporary database. Each of the three candidate revisions above emitted the complete sets. The second PR’s title omits both A279144 paths.

| Public input | Changed paths emitted per revision | Both reported proof paths present |
| --- | ---: | --- |
| [#192837](https://github.com/lefttosolve2/open-math-agents/pull/192837/files), head `64afc81f0ce9` | 12 | Yes |
| [#195051](https://github.com/lefttosolve2/open-math-agents/pull/195051/files), head `d82b9ca740ea` | 49 | Yes |

The proof files were `proofs/oeis-a279144.R1.H2.R2.H1.R1.H1.lean` and `proofs/oeis-a279144.R1.H2.R2.H2.R1.H1.lean`. All 13 index tests and the publisher integration test passed on `ba870e0c`. The replay used public metadata and simulated network replies. It did not exercise a production desk lease. These cases supply a regression check for #185733, so a competing implementation would duplicate existing work.

The authenticated GitHub account was sturdy4days. Its attempt to add the cross-reference to #198257 returned HTTP 403, “Resource not accessible by integration.” A subsequent read showed zero comments. The [prepared comment](issue-198257-comment.md) is ready to post.
