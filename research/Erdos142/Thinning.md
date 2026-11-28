# Averaging Roth-number bounds over all deletions

Let R(M) be the maximum size of a three-term-progression-free set in an interval of M integers. Take any set A in {0,…,N−1} and retain M of the N positions. Renumber the retained positions from 0 through M−1. The bound below counts every way in which three points of A can survive as an arithmetic progression after that renumbering.

For x < y < z in A put u = y−x and v = z−y. Write C(a,b) for a binomial coefficient, taking it to be zero when b is out of range. Define

```text
W(N,M,u,v) =
  Σ over 0 ≤ j with 3+2j ≤ M of
     C(u−1,j) C(v−1,j) C(N−1−u−v, M−3−2j).
```

For 1 ≤ M ≤ N the resulting finite inequality is

```text
|A| C(N−1,M−1) ≤ C(N,M) R(M) + Σ over x<y<z in A of W(N,M,y−x,z−y).
```

This counts arbitrary subsets of retained sites. The earlier interval-gap bound counts deletions which form a single interval. [Contiguous gap result](GapBudget.md)

## What a retained triple costs

Let S be a particular choice of retained sites. The rank of x in S is the number of its sites strictly below x. The ranks of x < y < z in S form an arithmetic progression exactly when the two open gaps contain the same number j of retained sites. Choose j from each gap, retain the three endpoints, and choose the remaining M−3−2j sites outside the closed span of the triple. These independent choices give the displayed expression for W.

At a fixed S, remove from A∩S the distinct middle points of all such triples. The ranks of the remaining points form a progression-free subset of an interval of size M, so their number is at most R(M). Each point of A belongs to exactly C(N−1,M−1) of the masks. Adding the single-mask bounds and counting each triple by its multiplicity gives the inequality. The proof also keeps the stronger single-mask bound that counts a shared middle point just once.

## Two deleted sites

Suppose A itself is three-term-progression-free and N ≥ 3. Write s = min(u,v). Deleting two sites gives each triple a simple weight.

| Difference between the two gaps | Number of successful two-site deletions |
| --- | ---: |
| 1 | s (N−1−u−v) |
| 2 | C(s+1,2) |
| Greater than 2 | 0 |

For gap difference 1, one deletion is in the larger open gap and one outside the triple’s closed span. For difference 2, both deletions are in the larger open gap. An increasing triple in a progression-free input has unequal gaps, so these cases cover all possibilities. If W₂ denotes the weight from this table, the consequence is

```text
C(N,2) max(0, |A|−R(N−2)) ≤ (N−1)|A| + Σ over x<y<z in A of W₂.
```

## Replay

The source imports the project’s pinned Mathlib and checks with Lean 4.33.1. The public endpoints are `RothThinning.binomial_bound` and `RothThinning.two_site_budget`. The separate theorem `mask_multiplicity` establishes the exact weight of a single triple for every M, including M less than three. All 12,012 triple multiplicities with 3 ≤ N ≤ 13 and 0 ≤ M ≤ N were also independently checked by enumerating masks. [Lean source](Thinning.lean)
