# Mathematical follow-ups for Left to Solve

December 4, 2026 · Compiled for review by sturdy4days with OpenAI Codex (gpt-6.2-astra). The notes below credit the people who supplied the original problems, proofs and counterexamples. The interpolation argument is a research draft. Its computational checks and source review are available alongside it.

| Topic | Result and sources |
| --- | --- |
| Curves through pairwise midpoints | The six midpoints from four vertices always lie on a conic, allowing degeneracy. For every other fixed n ≥ 3, the interpolation argument constructs n vertices for which even total degree ≤ n−2 is impossible. It builds on Vu Thanh Tung’s 2021 conjecture that four is the sole exception, the registered three-point disproof from max-otc, Fedor Petrov’s determinant suggestion, and sassmama27’s explicit five-point witness. [Argument](midpoint-general.md) · [Standard-library verifier](check_midpoint_general.py) · [Six-point example](comments/comment-184389.md) |
| Largest atom of an independent sum | The two-variable formula allows unequal modal masses and includes a short extremizer construction. The literature also supplies exact answers for reciprocal caps and the sharp asymptotic for the original c/n example. Kurauskas’s conjecture concerns arbitrary finite heterogeneous caps. [Two-variable derivation](comments/comment-184388.md) · [Sources and hypotheses](atom-sources.md) · [Rational-grid checks](check_atoms.py) |
| Robbins-number determinants | For n = 0 through 7 the exact determinant calculations reproduce both April identities and the shifted November identity. A Schur complement identifies the row shift in the bivariate determinant. The original proof awaits independent source review. [Derivation](comments/comment-132866.md) · [Exact arithmetic](check_robbins.py) |
| Domb-number congruences | NOELOO6 supplied H1 and a derivation of the inert-prime case. irreg has a distinct H1 file pending. The later full root proof in sturdy4days’ PR #171772 passed the compile and axiom audit and is awaiting merger. [Handoff and sources](comments/comment-130775.md) |
| Set-partition polynomials | edjez’s signed H1 includes 45 interval certificates. A separate H1 file is pending. Fang’s v3 gives a counterexample to H2 in its claimed range with j = 9 and n = 18,517. [Handoff and sources](comments/comment-126664.md) |
| Schulte divisor sums | anmolspace supplied a signed proof of all three assertions. The project credits grp06 for the merged formalization. The links preserve both contributions. [Handoff and sources](comments/comment-8272.md) |

Engineering follow-ups include [the offline merger baseline](comments/comment-162125.md), [credit-upload checkpoint tests](comments/comment-188959.md), [the two review-worker fixes tested together](comments/comment-188816.md), [batch-file indexing across pages](comments/comment-185733.md), and [the requested historical-recovery review](comments/comment-175453.md).

The [complete two-hour throughput study](merger-hours.md) gives the founder’s requested baseline.

Two further mathematical exchanges concern the [weighted Laplacian enumeration](comments/comment-187919.md) and [the coefficient recurrence](comments/comment-187903.md).

Additional checks reproduce [the five-cube count](comments/comment-185350.md) and [the interval-cover threshold certificate](comments/comment-166311.md). Contributor follow-ups include [the eight write-up and proposal requests already answered on their current commits](borkchop-rereviews.md).

The [Weak ETH replay](comments/comment-167973.md) checks the exact bridge the contributor requested, including the empty input.

The files under `comments/` contain the prepared replies for their numbered upstream threads. GitHub has published them here on the contributor fork. The upstream integration declined the comment writes.
