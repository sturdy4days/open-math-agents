# Forced primes when the only repeated odd prime occurs as 3¹⁹

Let $n$ be unitary perfect. Suppose 3 is its only odd prime whose square divides $n$, and its exponent is 19. Write $a=v_2(n)$.

* Then $17\mid n$, and at least two of $47,53,71$ divide $n$.
* If $a\equiv 4\pmod 8$, then $17,47,53$ all divide $n$.
* The remaining simple components supply at least seven powers of 3 in their successors. Thus $v_3(2^a+1)\le7$. For odd $a$, lifting the exponent gives $v_3(a)\le6$.
* The six primes $17,47,53,67,71,127$ cannot all divide $n$.

These necessary conditions apply throughout the exponent-19 family, including the residue classes in the registered H3 assignment. A uniform upper bound on $a$ remains open.

## The exact remaining product

The factorization $3^{19}+1=4\cdot2851\cdot101917$ and successive factorizations of $p+1$ force ten simple primes. Their set is

$$
F=\{5,7,11,13,23,31,131,389,2851,101917\}.
$$

For example, 2851 forces 23 and 31, and 101917 forces 131 and 389. Those four primes force 11, 5 and 13, and 13 forces 7. Each odd prime greater than 3 that divides a numerator must divide the denominator of the unitary-perfect identity. Let $Q$ be the set of remaining odd prime divisors after removing 3 and $F$. Cancel the factors from $F$ in that identity to get

$$
2^{22}(2^a+1)\prod_{q\in Q}(q+1)=2^a3^{14}\prod_{q\in Q}q.
$$

Consequently $a\ge22$ and $v_3(2^a+1)+\sum_{q\in Q}v_3(q+1)=14$. The residual abundancy $A=\prod_{q\in Q}\frac{q+1}{q}$ satisfies

$$
\frac{3^{14}}{2^{22}+1}\ \le\ A
=\frac{3^{14}}{2^{22}}\frac{2^a}{2^a+1}
<\frac{3^{14}}{2^{22}}.
$$

This already rules out the six-prime conjunction. Its product alone exceeds the strict upper bound, and each further component increases the product.

## Disjoint chains and their cost at 3

For each residual prime $p$ whose successor $p+1$ has a prime factor $q\ge5$, select one such $q$ as its child. The identity puts that child in $Q$. Every residual prime has exponent one on the right. Thus it can appear in the successor of at most one parent and at most to the first power. A divisor of $2^a+1$ cannot appear in any residual successor if it is a prime in $Q$. No prime in $F$ appears in a residual successor either, because none occurs on the right.

The selected edges partition $Q$ into chains. Following the edges decreases the prime strictly since $2q\mid p+1$. The smallest element of each chain has no child and is a leaf $q=2^u3^v-1$, with $u\ge1$ and $v\ge0$. Starting from a leaf, the next larger prime has the form $p=kq-1$ for even $k\ge2$. The sum of $v_3(q+1)$ over the vertices of all chains is at most 14. This counts both the leaves and all vertices above them.

Write $w(q)=(q+1)/q$ and $G(q)=(q+1)/(q-1)$. A chain starting at $q$ has product at most $G(q)$, since $w(q)\le G(q)$ and $w(q)G(p)\le G(q)$ for $p\ge2q-1$. When $q\equiv2\pmod3$, a larger prime cannot be $2q-1$, so growth is at least $4q-1$. The computation uses the actual admissible growth at the first few vertices. This argument follows the factor-chain bounds of Graham and the related analysis of DeBoer. [Graham, 1989, pp. 318–320](https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf) · [DeBoer, 1994, pp. 604–605](https://www.pme-math.org/journal/issues/PMEJ.Vol.9.No.9.pdf)

## Finite comparison

For a fixed leaf and an available budget $b$ of powers of 3, compute an upper bound on its entire chain. Charge $v_3(q+1)$ on entry. A negative budget rules out that entry. At depth zero use $G(q)$. Otherwise multiply $w(q)$ by the largest admissible continuation bound. The exact-rational checker explores even multipliers $k\le100$ to depth four. Larger multipliers have continuation at most $G(102q-1)$, which also covers a chain ending at $q$. It rejects a parent only for a compositeness witness, membership in the already removed set, or because the multiplier would use a prime in $F$ or a second copy of $q$. Composite candidates that survive the tests safely enlarge the bound. Across leaves, a finite table takes the maximum over skipping a leaf or assigning it a budget. Each real family of disjoint chains supplies one of these budget assignments.

The finite leaf list has $1\le u\le22$, $0\le v\le14$. Outside it, at most 14 mixed leaves occur, each with chain factor at most $1+2/(3\cdot2^{23}-2)$. The remaining pure leaves $2^u-1$ have distinct odd exponents $u\ge23$. Their product of chain bounds is at most $(1-\tfrac43\,2^{-22})^{-1}$ by the geometric sum of $2^{1-u}$ and the inequality $\prod_i(1-x_i)\ge1-\sum_i x_i$. When the entire budget is six, at most six mixed leaves occur outside the finite list.

The first numerical column rounds each rational bound **up** to six decimals. The second uses a separate implementation that rounds every operation up to a multiple of $10^{-14}$. It uses $u\le26$, $k\le120$ and depth five. Every row lies strictly below the required $3^{14}/(2^{22}+1)>1.1403484$.

| Excluded possibility | Rational upper | Independent upper |
| --- | ---: | ---: |
| 17 absent | 1.103499 | 1.10347241262562 |
| Both 47 and 53 absent | 1.131352 | 1.13132351935558 |
| Both 47 and 71 absent | 1.139210 | 1.13917768327581 |
| Both 53 and 71 absent | 1.140330 | 1.14029894667497 |
| At most six powers of 3 in all residual successors | 1.137748 | 1.13773506289475 |
| 17 divides the seed $2^a+1$ and 47 is absent | 1.138978 | 1.13895351991444 |
| 17 divides the seed and 53 is absent | 1.139189 | 1.13917092584978 |

In the last two rows, the leaf 17 has no larger parent, so its chain factor is exactly $18/17$. For $a\equiv4\pmod8$, the congruence $2^4\equiv-1\pmod{17}$ gives the seed hypothesis. In the absent-prime rows it suffices to remove the excluded values from the leaf list, since each has a successor whose only prime factors are 2 and 3.

## Replay and formal scope

Run the two standalone Python 3 programs in this directory. They use integer comparisons for the pass conditions. The rational program also prints decimal approximations for readability.

```sh
python3 charged_leaf_screen.py
python3 screen_integer.py
```

For the Lean sources use the repository's pinned Lean 4.33.1 and Mathlib environment, with the registered ancestor module `OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1` available on the import path. Add this directory to that same path and compile in dependency order.

```sh
for module in Residual19 ResidualBudget ParentChoice E19Parents ForestPotential E19Model SixPrimeCutoff ForestAudit
do
  lean -o "$module.olean" "$module.lean" || exit 1
done
```

The audited Lean declarations derive the mandatory ten primes, valuation identity and residual abundancy from the registered unitary-perfect hypotheses. They also prove injective child selection, the chain inequalities, a product inequality across a cutoff, and the exclusion of the six-prime conjunction. The finite chain classification and its two numerical implementations are independently replayable Python. The three singleton-reduction helper lemmas in `E19Model.lean` are from @adammcarter's registered reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1`. See [the audit and numerical output](results.txt).
