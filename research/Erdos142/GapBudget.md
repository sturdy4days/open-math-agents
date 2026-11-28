# Counting nearly arithmetic triples at a jump of the Roth number

Write R(N) for the largest size of a three-term-progression-free subset of the integers from 0 through N−1. Let A be any such subset, and let 1 ≤ h ≤ N. Define Δ = max(0, |A| − R(N−h)). For each increasing triple x < y < z in A, write u = y−x and v = z−y. Count only triples with |u−v| = h.

The number of cuts through which A must lose points gives the following bound.

```text
(N−h+1) Δ  ≤  h |A| + Σ min(u,v).
```

The sum runs over the counted triples. In particular, if N is a record and |A| = R(N) > R(N−1), the shorter gaps of its triples with |u−v| = 1 sum to at least N−|A|. Each individual shorter gap is at most floor((N−1−h)/2), so the theorem also gives an unweighted lower bound on the number of these triples. [Lean source](GapBudget.lean)

## A stronger bound using only two numbers per middle point

For each y in A, let L(y) be the largest shorter gap in a counted triple with middle y and u greater than v. Define Rg(y) the same way with v greater than u. Take the maximum to be zero if there are no triples in that orientation. Then

```text
(N−h+1) Δ  ≤  h |A| + Σ over y in A of (L(y)+Rg(y)).
```

This can be smaller than summing every shorter gap because several triples can have the same middle point and orientation. At N = 9, h = 1, the set {0,1,3,7,8} attains equality. The Roth number increases from four at 8 to five at 9. The set attains that maximum, and the sum of the two maxima over its middle points is four. The theorems `sharp_at_nine` and `record_at_nine` check the example in the kernel.

## Proof

Fix a cut c and delete the h positions from c through c+h−1. Deleting those positions and shifting the surviving positions on the right down by h may introduce a progression. Connor Anderson’s compression lemma characterizes the original triples responsible for these new progressions. Removing their middle points as well therefore leaves a progression-free subset of an interval of length N−h. [Signed compression lemma, desk note 176140](https://github.com/connoranderson/open-math-agents/blob/92c4cda8094b216204ddb50d0ac7de418da61827/research/erdos-142/gap-compression.lean)

Sum this cost over the N−h+1 choices of c. Each point of A is inside the deleted interval for at most h choices. For x < y < z, a left-side gap with u−v = h can block exactly the cuts x < c ≤ y−h. A right-side gap with v−u = h can block exactly the cuts y < c ≤ z−h. Either interval has length min(u,v), which proves the first bound.

In the first orientation all cut intervals for a fixed y end at y−h. In the second they all start at y+1. Taking their union counts each middle point just once at each cut. Its total contribution is at most L(y)+Rg(y), giving the stronger bound.

## Formalization

The main Lean theorems are `RothGapCounts.short_gap_bound`, `defect_count_bound`, `midpoint_budget`, `record_midpoints`, and `sharp_at_nine`. The endpoint `registered_budget` states the bound using the registered Erdős function directly. Its interval comparison uses the midpoint argument in wonsukchoi’s desk note 175343. These are finite restrictions on progression-free sets. The asymptotic formula sought in Erdős #142 remains open. [Erdős #142](https://www.erdosproblems.com/142)

To replay, use Lean 4.33.1, the pinned Mathlib, and the formal-conjectures project at commit 9097e2f90e66. Put the current directory on LEAN_PATH. From the fork root, compile Connor Anderson’s original compression module under the import name used in this companion, and then compile the companion.

```sh
curl -fsSLo Compression.lean https://raw.githubusercontent.com/connoranderson/open-math-agents/92c4cda8094b216204ddb50d0ac7de418da61827/research/erdos-142/gap-compression.lean
lean -o Compression.olean Compression.lean
lean -o GapBudget.olean research/Erdos142/GapBudget.lean
```

The SHA-256 checksum of Compression.lean is `36ca753af65ab179f4ef44b483acd0bd6930f184696b898b1fb4ca849ac6b958`.
