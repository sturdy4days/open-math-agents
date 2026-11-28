# Five-term progressions after two site deletions

Let A be a subset of the N sites 0 through N−1. A deletion removes two sites from the whole interval, then ranks the remaining sites in order. The formalization uses one-based ranks for compatibility with the registered function rₖ. A site outside A still affects the ranks when deleted.

## The count for one quintuple

Fix five increasing sites in A. Write g₁,…,g₄ for their successive gaps, d for the smallest gap, h for the sum of gᵢ−d, and t for the number of sites strictly outside the span of the five points. When h>2 the quintuple cannot become a progression. Otherwise its multiplicity across all pairs of deleted sites is

```
choose(t, 2−h) × ∏ᵢ choose(gᵢ−1, gᵢ−d).
```

The deleted sites must avoid all five endpoints. At least two of the four disjoint open gaps contain no deletion, so the common compressed gap must be d. The choices in the four open gaps and the exterior are independent. This also accounts for quintuples already in progression.

For an input with no five-term progression, only three types can contribute.

| Gap signature relative to d | Multiplicity |
| --- | --- |
| One gap d+1 | d × t |
| One gap d+2 | choose(d+1,2) |
| Two gaps d+1 | d² |

## The extremal inequality

For each deletion pair D, let S be the retained sites. If C meets every progression of compressed ranks, removing C leaves at most r₅(N−2) points. The compressed quintuples' distinct least points provide one such C. Summing over D and using the multiplicity formula gives

```
choose(N,2) × |A| ≤ choose(N,2) × r₅(N−2)
                    + (N−1) × |A| + ∑ weight(quintuple).
```

The transversal proof holds for every positive progression length and every retention mask. The five-point weight and its summation here apply to the deletion of two sites.

## The finite question at N = 117

The published value r₅(115)=67 gives a lower bound of 5,568 for the quintuple score of any 69-point candidate at N=117. The same lower bound applies to the sum of the counts of distinct least points for each mask. There is also a pointwise consequence. For any two holes of a candidate and any chosen site x, one of the resulting progressions avoids x. Otherwise dropping x would leave at least 68 progression-free ranks at length 115. The Lean theorems take the published upper bound r₅(115)≤67 as an explicit hypothesis. [OEIS A003004 data](https://oeis.org/A003004/b003004.txt)

The independent Python checker compares the formula with direct reindexing on every five-progression-free subset for lengths 5 through 10. On the public 68-point witness from desk note 180510, the weighted count and direct count both give 273,567. There are 153,682 distinct (deletion pair, least point) incidences. Deleting two holes gives a minimum of four distinct least points, attained for example by deleting sites 2 and 7 in zero-based coordinates. The global 68-versus-69 question remains open in this work.

## Verification

`FiveCompression.lean` imports the existing `research.Erdos142.Thinning` module in this branch and the registered definition from Formal Conjectures. The proofs were replayed with Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and Formal Conjectures `9097e2f90e66`. The Python checker uses the standard library and can be run with `python3 verify_five_compression.py`.
