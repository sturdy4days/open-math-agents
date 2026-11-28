# Three repeated odd primes in a 3-free unitary-perfect number

Every unitary-perfect number $n$ with $3\nmid n$ has at least three distinct odd prime divisors whose squares also divide $n$.

The earlier two-prime theorem gives two distinct repeated odd primes $r<s$ outside $\{5,17,29\}$. If these were the only repeated odd primes, both would exceed five. The unitary-divisor product and $v_2(n)\ge10$ would then give a finite set of terminal primes $L$ with

$$
2\le \frac{1025}{1024}(1+r^{-2})(1+s^{-2})
  \prod_{p\in L}\frac{p+1}{p-1}.
$$

Each $p\in L$ is simple, is congruent to one modulo three, and has $p+1$ supported on $2,r,s$. The verified lower bound $v_2(n)\ge242$ supplies the required binary exponent. [Two-prime theorem and proof](https://github.com/sturdy4days/open-math-agents/blob/4a3bca9f3eedf7d948b867d0c1b26214792206c3/research/Erdos1052/FiveRepeated/FiveRepeated.md)

Graham's proof for numbers with squarefree odd part is earlier work on the prime-factor chains used here. [Graham's paper](https://www.fq.math.ca/Scanned/27-4/graham.pdf)

A simple odd prime $p$ chooses one simple odd prime child dividing $p+1$ whenever it has one. Two parents choosing the same child would force the child's square to divide $n$. Also, $q\mid p+1$ for an odd prime child $q$ implies $2q\le p+1$. These two facts give the displayed inequality by cancellation of the positive chain factors.

Write $p+1=2^{i+1}r^j s^k$ for a terminal and put $d=\lfloor i/2\rfloor$. For fixed $d,j,k$, each possible $p+1$ is either $2v$ or $4v$, where $v=4^d r^j s^k$. The congruence $p+1\equiv2\pmod3$ selects at most one. Thus distinct terminal primes give distinct triples $(d,j,k)$. Their gains satisfy $(p+1)/(p-1)\le(1-1/v)^{-1}$.

Across all triples the sum of $1/v$ is at most $(4/3)(r/(r-1))(s/(s-1))$. The finite proof uses a product of three finite geometric sums. Remove $(0,0,0),(1,0,0),(2,0,0)$, whose reciprocals sum to $21/16$. The first coordinate triple admits no terminal $p\ge5$. The second admits only $p=7$, and this prime is excluded if $r=7$. The product at the remaining two small triples is at most $64/45$, or $16/15$ if $r=7$. On all remaining triples, $\prod(1-1/v)\ge1-\sum 1/v$.

| Prime ranges | Remaining reciprocal sum at most | Upper bound for $\sigma^*(n)/n$ |
| --- | ---: | ---: |
| $r=7,\ s\ge11$ | $287/720$ | $4689375/2567257 < 1.827$ |
| $r\ge11,\ s\ge13$ | $199/720$ | $21258500/10653929 < 1.996$ |

Both bounds are strictly below two. The argument leaves open whether a 3-free unitary-perfect number exists.

## Lean verification

The endpoint ThreeRank.three_repeated_odd uses the original Erdos1052.IsUnitaryPerfect predicate. SupportForest.lean and SupportRatio.lean apply the cancellation to any finite repeated odd support. PairGrid.lean and PairCoordinates.lean prove the geometric bound and injectivity. RankThree.lean combines these with ThreeFree17.two_repeated_outside. The separate check_fractions.py reproduces both final inequalities using exact rational arithmetic.

The source archive checks 31 modules against formal-conjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53 and Lean 4.33.1. From that checkout with FormalConjecturesUtil available, extract the archive and run `lake env python /path/to/RankThree/replay.py`. [Source archive](RankThree.zip) · [Verification record](verified.txt)
