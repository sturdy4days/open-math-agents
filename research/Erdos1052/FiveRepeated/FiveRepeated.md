# Two repeated odd primes outside 5, 17 and 29

Every unitary perfect number $n$ coprime to 3 has **at least two distinct odd primes outside $\{5,17,29\}$ whose squares divide $n$**. In particular, if $v_{17}(n)\equiv2\pmod4$, then **at least five distinct odd primes occur to exponent two or higher**. In that residue class 5, 17 and 29 already repeat, by the earlier unitary-divisor factorization of $1+17^{v_{17}(n)}$. [Three-prime case and prior work](../ThreePrimeSupport/ThreePrimeSupport.md)

## Introducing the fourth prime

The three-prime case produces one repeated prime $r$ outside $\{5,17,29\}$. Suppose every repeated odd prime belongs to $\{5,17,29,r\}$. All remaining odd primes are simple and congruent to 1 modulo 3. Bound their contribution to the unitary divisor sum by descending chains of primes. A terminal prime $q$ has $q+1=2m$ where $m=2^i5^j17^k29^l r^h$, and $q\ne r$. Each terminal contributes at most $G(q)=(q+1)/(q-1)=m/(m-1)$.

For $r\ge67$ the four-coordinate rectangle with $h=0$ from the three-prime proof contributes at most 1.7452. The reciprocal mass omitted from that plane is at most
$$
 \frac{1177}{25984}+\frac{2465}{896(r-1)}.
$$
The first term is the previous rectangle deficit. The second sums all positive powers of $1/r$ against the four-coordinate geometric sum. Since $\prod(1-x)\ge1-\sum x$, the product of all terminal gains is at most $1870575168/978610625<1.9115$. The factors for 2, 5, 17, 29 and $r$ multiply this by at most
$$
 \frac{1025}{1024}\frac{26}{25}\frac{290}{289}\frac{842}{841}
 \left(1+\frac1{67^2}\right).
$$
The resulting upper bound is strictly below 2. The inequality uses the earlier verified lower bound on $v_2(n)$ and the fact that $r^2\mid n$.

## Thirteen smaller primes

For each remaining $r$ we enclose the chain terminals in a five-coordinate rectangle together with its geometric tail. Inside the rectangle we discard a candidate $q=2m-1$ if it is too small, has the wrong residue modulo 3, equals $r$, or has a proper prime divisor from 5 through 47. Every actual terminal passes the screen. Composite survivors contribute positive overestimates.

When $r=11$, two sharper chain bounds are needed. If $13\mid p+1$ for a simple prime $p$, then $(p+1)/13$ is even and 2 modulo 3. The first multiplier gives 25, which is composite, so $p\ge103$. This yields $B(13)=(14/13)G(103)=56/51$. If $7\mid p+1$, the first possible $p$ is 13 and the remainder are at least 55. The resulting bound is $B(7)=64/51$. All other terminal gains use $G$. Lean verifies the chain inequalities with these two exceptions.

The final column bounds the unitary divisor sum divided by $n$, rounded upward to six decimal places.

| Fourth prime | Rectangle | Upper bound |
| ---: | --- | ---: |
| 7 | 6 × 3 × 2 × 2 × 2 | 1.962312 |
| 11 | 8 × 4 × 2 × 2 × 2 | 1.996805 |
| 13 | 8 × 4 × 2 × 2 × 2 | 1.991328 |
| 19 | 6 × 3 × 2 × 2 × 2 | 1.926310 |
| 23 | 7 × 3 × 2 × 2 × 2 | 1.988438 |
| 31 | 6 × 3 × 2 × 2 × 2 | 1.910958 |
| 37 | 8 × 3 × 2 × 2 × 2 | 1.980644 |
| 41 | 6 × 3 × 2 × 2 × 2 | 1.990422 |
| 43 | 6 × 3 × 2 × 2 × 2 | 1.959092 |
| 47 | 6 × 3 × 2 × 2 × 2 | 1.962003 |
| 53 | 6 × 3 × 2 × 2 × 2 | 1.973101 |
| 59 | 6 × 3 × 2 × 2 × 2 | 1.950650 |
| 61 | 6 × 3 × 2 × 2 × 2 | 1.960945 |

Unitary perfection requires this ratio to equal 2. Every possible fourth prime gives a contradiction, proving the existence of a second repeated prime outside the triple. The desk's uniform upper bound on $v_2(n)$ for arbitrary repeated supports remains open. [Registered reduction](https://github.com/lefttosolve2/open-math-agents/pull/15966)

## Verification

The 26-module source archive contains both endpoint proofs, the original unitary-perfect definition and the registered ancestor lemmas. All rational comparisons are checked by Lean. The independent arithmetic script reproduces the table and the large-prime upper bound using integer and rational arithmetic. From the pinned formal-conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with `FormalConjecturesUtil` built, extract the archive and run `lake env python /path/to/FiveRepeated/replay.py` using Lean 4.33.1. Run `python audit_five.py` inside the archive to verify the arithmetic separately. [Endpoint statements](FiveRepeated.lean) · [Source archive](FiveRepeated.zip) · [Verification record](verified.txt)
