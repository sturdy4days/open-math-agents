# A repeated odd prime outside 5, 17 and 29

Let $n$ be a unitary perfect number with $3\nmid n$. There exists an odd prime $p\notin\{5,17,29\}$ such that $p^2\mid n$. Consequently, if $v_{17}(n)\equiv2\pmod4$, then **at least four distinct odd primes occur to exponent two or higher**. These statements hold for every value of $v_2(n)$.

The second conclusion uses a result of @596050. The unitary divisor sum includes the factor $1+17^{v_{17}(n)}$, which is divisible by $1+17^2=2\cdot5\cdot29$ in this residue class. Thus 5 and 29 divide $n$. Each occurs to even exponent because it is 2 modulo 3 and $3\nmid n$. The new prime supplies the fourth. [Prior Lean proof](https://github.com/596050/open-math-agents/blob/2db165b0ccdb7ce28c6555642ed830d50fd745e3/research/Erdos1052ThreeFree17.lean)

## Why the three primes cannot suffice

Suppose every repeated odd prime belongs to $\{5,17,29\}$. All other odd prime divisors occur once and are 1 modulo 3. If one of them, $q$, divides $p+1$ for another such prime $p$, then $q$ can divide only one such successor. This follows from the multiplicity of $q$ on the right side of the unitary-divisor identity. At each $p$ with at least one such divisor, select one $q$. The chosen edges form disjoint descending chains. On each chain the product of the factors $(p+1)/p$ is at most $(q+1)/(q-1)$, where $q$ is its last prime. Every prime divisor of $q+1$ belongs to $\{2,5,17,29\}$. The unitary identity and the chain estimate use the work of Subbarao and Warren, Graham and DeBoer, and the registered Lean reductions by @adammcarter. [Earlier chain estimates and references](../SmoothLeaves/SmoothLeaves.md)

For each terminal prime $q$, set $m=(q+1)/2=2^i5^j17^k29^l$. Its contribution is bounded by $m/(m-1)$. Distinct primes give distinct exponent tuples. In the rectangle $0\le i<8$, $0\le j<3$, $0\le k,l<2$, there are 96 tuples and just 23 values for which $2m-1\ge5$ is prime and 1 modulo 3. Their entire product of bounds is less than 1.745197. Lean uses the simpler upper bound $9/5$.

The sum of $1/m$ over any finite set of exponent tuples is at most $(2\cdot5/4)(17/16\cdot29/28)=2465/896$, by four geometric sums. Subtracting the sum for all 96 tuples bounds the tail by $1177/25984<1/20$. The inequality $\prod_x(1-x)\ge1-\sum_x x$ for $0\le x\le1$ bounds the product of the remaining terminal factors by $20/19$. Thus all the simple-prime chains together contribute at most $(9/5)(20/19)<19/10$.

Write $a=v_2(n)$. The previously verified lower bound $a\ge242$ supplies $a\ge10$. Each of 5, 17 and 29 is either absent or occurs at least twice. The unitary-divisor sum divided by $n$ is therefore at most

$$
\frac{19}{10}\frac{1025}{1024}
\frac{26}{25}\frac{290}{289}\frac{842}{841}
=\frac{4263467}{2145536}<2.
$$

Unitary perfection requires equality to 2. [Earlier bound on the exponent of 2](https://github.com/sturdy4days/open-math-agents/blob/e23143be3b2df56e39f261fe644e53802f1ccd8a/research/Erdos1052/TwoAdic242.lean)

## Verification

The source archive contains the 15 Lean modules for both endpoints and an independent rational-arithmetic check. It uses Lean 4.33.1 with formal-conjectures at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. From the pinned checkout with `FormalConjecturesUtil` built, extract the archive and run `lake env python /path/to/ThreePrimeSupport/replay.py`. Run `python audit_grid.py` inside the archive for the independent numerical check.

The desk assignment asks for a uniform upper bound on $v_2(n)$ in a larger class of 3-free unitary perfect numbers. This exclusion rules out an entire support and gives a lower bound on the number of repeated primes in one residue class. The requested upper bound remains open. [Source archive](ThreePrimeSupport.zip) · [Endpoint statements](SupportExclusion.lean) · [Verification record](verified.txt)
