# All three-hole progression-free subsets between the third and fourth blocks

Let `3k ≤ N ≤ 4k−4`, and put `s = 4k−N`. A `k`-term arithmetic progression always has positive common difference. Three disjoint blocks of length `k` show that an AP-free subset of `[1,N]` has at most `N−3` elements. We count all subsets attaining this bound, including the cases in which the count is zero.

Write `e₋ = (k−1) mod 6` and `e₊ = (k+1) mod 6`. For an integer `z > 0`, put `m = ceil(z/6)` and

```
F(z) = m(m+1)(z−4(m−1))/2.
```

Set `F(z) = 0` for `z ≤ 0`. The number of distinct `k`-AP-free subsets of `[1,N]` of size `N−3` is

```
F(s−2e₋) + F(s−2e₊).
```

In particular, `r_k(N)=N−3` if and only if `s > 2 min(e₋,e₊)`. For `s = 6`, as `k mod 6` runs from 0 to 5, the counts are `4, 8, 4, 2, 0, 6`. These count actual subsets, so a set and its distinct reflection both contribute. As `s` grows within the band, the count is `s³/108 + O(s²)`, uniformly over `k mod 6`. The fraction of the ordinary gap patterns surviving the step-two and step-three restrictions therefore tends to `1/18`.

## Which triples work

Let `1 ≤ x < y < z ≤ N` be the three holes. Every ordinary block of `k` consecutive integers meets them exactly when

```
x ≤ k,      y−x ≤ k,      z−y ≤ k,      N−z < k.
```

For difference two, the first `k` odd numbers and the first `k` even numbers both avoid `z`, since `z ≥ N−k+1 ≥ 2k+1`. They force `x,y` to have opposite parity. The last `k` numbers of either parity avoid `x`, forcing `y,z` to have opposite parity. Conversely, under the ordinary gap bounds, every length-`k` step-two progression with the parity of `y` contains `y`. Its first term is at most `N−2k+2`, and `N−2k+1 ≤ y ≤ 2k`. A progression of the other parity meets `x` if it begins at or before `x`. If it begins later it meets `z`, since `z−x ≤ 2k`.

For difference three, progressions starting at `1,2,3` force the holes to occupy all three residue classes. Conversely, each hole lies between `N−3k+1` and `3k` by the ordinary gap bounds. For a given step-three progression the hole in its residue class is therefore between its first and last terms. No larger positive difference occurs in the band.

Thus the ordinary gap conditions suffice precisely when the successive gap lengths `y−x` and `z−y` are both `1 mod 6` or both `5 mod 6`. Indeed, the two differences must be odd. They must also be nonzero and have nonzero sum modulo three, so they have the same nonzero residue modulo three.

## Enumeration

Introduce the nonnegative gap deficits and the left offset

```
u = k−x,       d = k−(y−x),       e = k−(z−y).
```

The ordinary gap conditions become `u+d+e < s`. Conversely, every such triple gives ordered, in-range holes `(k−u, 2k−u−d, 3k−u−d−e)`. The residue condition says that `d,e` are both `e₋ mod 6` or both `e₊ mod 6`. These cases are disjoint. In one case write `d = t + 6i`, `e = t + 6j`, with `t = e₋` or `e₊`. The remaining condition is

```
u + 6(i+j) < s−2t.
```

For a given `h = i+j`, the ordered pair has `h+1` choices and the offset has `s−2t−6h` choices. Summing these products gives `F(s−2t)` and the claimed formula.

## The extremal value in the remaining cases

The same band admits a complete scalar evaluation. If the count is positive, `r_k(N)=N−3`. If it is zero, `r_k(N)=N−4`. To see that four holes always suffice for `k ≥ 12`, take the greatest integer `b ≤ k` coprime to 6. The residues 1 and 5 modulo 6 give `b ≥ k−3`, so `5b > 4k−4 ≥ N`. Delete the positive multiples of `b` in the interval. There are at most four. Each allowed difference is 1, 2 or 3 and is coprime to `b`, so the first `b` terms of each progression include a multiple of `b`.

For `4 ≤ k ≤ 11`, the following choices at the largest interval length `4k−4` suffice. Their restrictions to shorter intervals retain the four-hole upper bound. Checking a row only requires the three possible positive differences.

| k | Four deleted sites |
|---|---|
| 4 | 1, 2, 6, 9 |
| 5 | 1, 2, 7, 12 |
| 6 | 1, 5, 10, 15 |
| 7 | 1, 4, 11, 18 |
| 8 | 1, 7, 14, 21 |
| 9 | 1, 10, 17, 24 |
| 10 | 3, 13, 20, 27 |
| 11 | 1, 8, 19, 30 |

## Scope and prior work

Landman, Robertson and Culver give the mixed van der Waerden threshold for when three exceptional colors cease to suffice in many of these parameters. Their section 3 treats `w₂(k;4)` and explains the role of small prime divisors. The result above enumerates every optimal subset throughout the entire stated band. The fixed-`k` asymptotic order asked for in Erdős 142 remains open. [Some New Exact van der Waerden Numbers, Integers 5(2), 2005, A10](https://arxiv.org/abs/math/0507019)

## Reproduction

`ThreeHoleEnumeration.lean` proves `Erdos142ThreeHoles.count_subsets` for the cardinality of the family of actual finite subsets using the same `Set.IsAPOfLengthFree` as the registered problem. `layouts_twice` evaluates both summands exactly, and `attain_iff` gives the threshold test. The argument for four deletions in the zero-count cases is given above. The Lean file covers the three-hole classification and count. The bridge unpacking the progression-free predicate comes from @mucoucah's Erdős 142 reduction R3.

I used Lean 4.33.1, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Seven audited declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`. With the formal-conjectures environment built, the source can be checked with `lake env lean ThreeHoleEnumeration.lean`. `python3 check_counts.py 23` independently tests every positive common difference for every triple in all 210 admissible intervals through `k=23`, covering 7,603,925 triples, and verifies the eight displayed four-hole witnesses.
