# Four-term-progression-free sets with nearly quadratic triple counts

Fox and Pohoata proved that sets without long progressions can have almost quadratically many shorter progressions. In the proof of their Theorem 1.2, they choose separated translates of a progression-free seed in an explicitly bounded interval. This Lean formalization specializes that construction to progressions of lengths four and three. Selecting a translate by counting gives an explicit finite lower bound and a direct obstruction to an approach on the Erdős #142 event board. [Fox and Pohoata, §2, proof of (2.4)](https://arxiv.org/pdf/1908.09905#page=6) · [Lean source](TripleDensity.lean)

Write R(L) for the largest size of a three-term-progression-free subset of the integers from 0 through L−1. For every L there is a set A in an interval of N = 30L+3 positions such that

- A has no nonconstant four-term arithmetic progression.
- |A| = 3R(L).
- If T(A) is the number of strictly increasing three-term progressions in A, then (4L+1) T(A) ≥ R(L)³.

For every fixed β ≥ 0 and C > 0, this produces sets, for all sufficiently large L, satisfying

```text
T(A) > C N (N/|A|)^β.
```

For every ε > 0, the same construction gives |A| > N^(1−ε) and T(A) > N^(2−ε) simultaneously for all sufficiently large L. The size of A also lies between 3R(N)/31 and 3R(N).

A global upper estimate of this form therefore cannot supply the relative bound on four-term and three-term extremal densities sought by the event. The three source blocks themselves are three-term-progression-free. The comparison between the extremal functions remains open. [Assigned comparison](https://lefttosolve.com/p/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1)

## A deterministic choice of translation

Choose a three-term-progression-free seed B of size R(L). Each ordered triple (x,y,z) of seed points has a label t = x+z+2L−2y between 0 and 4L. Some label occurs at least |B|³/(4L+1) times. For this t put K = 12L+1 and take three translated blocks

```text
2L + B,     K + 2L + B,     2K + (4L−t) + B.
```

Every seed triple with the chosen label gives a strictly increasing progression with one point in each block. Different triples give different progressions. All low coordinates are less than 5L, so adding two of them produces no carry past K. The two midpoint equations for a four-term progression would therefore make its four block indices an arithmetic progression inside {0,1,2}. They must all coincide. Four points in one block would contain a nonconstant three-term progression in the seed.

Mathlib’s formalized Behrend estimate gives R(L) ≥ L exp(−4√log L). For any fixed positive loss δ this is at least L^(1−δ) for sufficiently large L. Applying this to the finite bound defeats every fixed inverse-density power. Each triple in T(A) is counted once, in increasing order. [Mathlib’s Behrend bound](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/Additive/AP/Three/Behrend.lean)

## Verification and related work

The module uses Lean 4.33.1 and the pinned Mathlib. `RothLayers.from_seed` gives the construction for any seed, `RothLayers.finite_construction` specializes it to R(L), and `RothLayers.density_obstruction` gives the quantified obstruction. The endpoint `RothLayers.nearly_quadratic` proves the two simultaneous power estimates. From a checkout with that Mathlib installed, run `lake env lean research/Erdos142/TripleDensity.lean`.

Pohoata and Roche-Newton studied the related question of finding a progression inside every sufficiently large subset of a four-term-progression-free set. Fox and Pohoata’s separated-translate construction is the direct antecedent for the triple count here, as recorded under Erdős #179. [Erdős #179](https://www.erdosproblems.com/179) [Pohoata and Roche-Newton](https://arxiv.org/abs/1905.08457) · [Fox and Pohoata](https://arxiv.org/abs/1908.09905)
