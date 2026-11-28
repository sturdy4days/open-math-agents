# Prime-factor cover for unitary perfect numbers with a single repeated odd prime of exponent 11

Let $n$ be unitary perfect. Suppose that 3 is the only odd prime whose square divides $n$ and that $v_3(n)=11$. Then

$$
5\mid n,\qquad 11\mid n,\qquad
(19\mid n\land23\mid n)\ \lor\
(19\mid n\land31\mid n)\ \lor\
(23\mid n\land31\mid n).
$$

This gives four disjoint cases for the registered problem of bounding $v_2(n)$: exactly 19 is missing from the triple, exactly 23 is missing, exactly 31 is missing, or all three occur. These restrictions hold without any residue conditions on $v_2(n)$. Each case still requires a uniform bound. The original numerical evidence and additional cardinality bounds are in the [exponent-11 study](../ExponentEleven/Eleven.md).

## The residual graph

Write $a=v_2(n)$. Removing 3 and the six forced prime divisors $7,17,67,83,331,661$ from the odd prime divisors of $n$ leaves a set $Q$ of simple primes satisfying

$$
2^{12}(2^a+1)\prod_{p\in Q}(p+1)=2^a3^8\prod_{p\in Q}p.
$$

The identity also forces $a\ge12$. Thus $\prod_{p\in Q}(1+1/p)\ge6561/4097$ and $\sum_{p\in Q}v_3(p+1)\le8$. Every prime $q\ge5$ dividing a successor $p+1$ belongs to $Q$ and divides the successor of at most one parent. At every $p$ for which such a child exists, choose one. The chosen edges partition $Q$ into chains. The smallest prime on each chain has a successor whose only possible prime factors are 2 and 3. Call these smallest primes the leaves.

## How the certificates work

For one proposed set of missing primes fix a rational $\lambda>1$ and set $d(p)=\min(3,v_3(p+1))$. The program tabulates a rational upper bound $P(p)$ for the local chain calculation. Outside the finite table it uses $G(p)=(p+1)/(p-1)$. Write $w(p)=(p+1)/p$ and $H(p)=P(p)/\lambda^{d(p)}$. The proofs check

$$
w(q)\le P(q)\le G(q),\qquad w(q)H(p)\le P(q)
\quad\text{whenever }p,q\in Q\text{ and }q\mid p+1.
$$

Multiplying along the chains cancels all internal factors and costs at most $\lambda^8$. Therefore the residual product is bounded by $\lambda^8\prod_{q\text{ leaf}}H(q)$.

The second inequality is automatic whenever $P(q)=G(q)$, since $p\ge2q-1$. For each table entry, all potential parents up to an explicitly certified threshold are tested as $p=2qk-1$. Above that threshold, monotonicity of $G$ proves the inequality. A tested parent can be excluded if it is composite, if it is a forbidden prime, or if its successor would require a forbidden prime. Every finite comparison uses rational arithmetic.

Only finitely many small leaves have $H(q)>1$. For a larger leaf $q\ge1024$ with $3\mid q+1$, $H(q)\le G(1024)/\lambda\le1$. Each remaining larger leaf has the form $2^u-1$ for a distinct odd $u>10$. The product of their $G(q)$ is at most $(1-4/(3\cdot2^{10}))^{-1}$. This follows by bounding the inverse factors $1-2^{1-u}$ using their geometric sum. The argument works for every finite set of such exponents, regardless of which Mersenne numbers are prime.

| Missing primes | Multiplier $\lambda$ | Upper bound, rounded upward |
| --- | ---: | ---: |
| 11 | 1.0065 | 1.579265 |
| 19 and 23 | 1.0090 | 1.575761 |
| 19 and 31 | 1.0090 | 1.560421 |
| 23 and 31 | 1.0075 | 1.593414 |

The lower bound $6561/4097>1.601415$ excludes all four rows. A separate proof gives $5\mid n$ with no multiplier table. When 5 is absent, there are at most eight mixed leaves and their only possible values below 53 are 11, 23 and 47. A mixed leaf $q$ has next parent at least $4q-1$, giving chain bound $(2q+2)/(2q-1)$. The only possible small pure leaf through exponent six is 31. Multiplying the mixed and pure bounds gives an upper bound below 1.578169.

## Verification and scope

The source archive includes the local chain lemmas, the finite rational comparisons, the factor-cover theorem and a proof combining the four conditional upper bounds. An independent integer replay checks the emitted table entries, the candidate parents, all 1,024 terminal inputs per case and the final rational comparisons. The table generator is outside the trusted Lean proof.

The four-case composition uses the exact residue lists in the upstream H1 declaration. The archive includes a replay against a copy of that declaration and records the corresponding upstream Git blob. The full upstream ancestor is a separate build. [Original registered definition](https://github.com/lefttosolve2/open-math-agents/pull/6856)

The factoring and multiplicity rules use the existing unitary-perfect reductions by @adammcarter. The chain bounds follow the approach of Graham and DeBoer. [Derivation and prior references](../SmoothLeaves/SmoothLeaves.md)

See [the source archive](FactorCover.zip) and [the verification log](verified.txt).
