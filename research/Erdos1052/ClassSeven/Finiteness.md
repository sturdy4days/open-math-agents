# Unitary perfect numbers with a fixed odd core

Fix the product $c$ of the full powers of odd primes that occur at least twice in $n$. For any cap $h$, **only finitely many unitary perfect numbers with this core have at most $h$ prime factors that occur once and are $7\bmod 24$.** The Lean theorem uses the original FormalConjectures predicate on $n$. It allows arbitrarily many prime factors in the other congruence classes. [Lean theorem](UnitarySeven.lean) · [Full source archive](FixedCoreForkArithmetic.zip)

Write $n=2^ac\prod_{s\in S}s$, where $S$ is the set of simple odd prime factors. In a balanced completion,
$$
(2^a+1)\sigma^*(c)\prod_{s\in S}(s+1)=2^{a+1}c\prod_{s\in S}s.
$$
For fixed $c$ and $h$, the proof gives computable functions of those two integers. Once $a$ reaches the exponent threshold, more than $h$ members of $S$ congruent to 7 modulo 24 occur below the size cutoff. For a prescribed lower endpoint $L$, the finite interval can be chosen above $L$. Lean also gives an explicit upper bound for the unitary perfect number itself. These bounds involve repeated exponentiation and factorials, which limit their practical use for enumeration. [Bound on the number itself](EffectiveUnitary.lean) · [Effective exponent bound](EffectiveSeven.lean) · [Finite-interval theorem](PrefixSeven.lean)

## Why this residue class appears

1. In the graph on $S$, draw an edge from $s$ to each support prime $q$ dividing $s+1$. The balance gives every vertex at most one incoming edge. The odd parts of the shifts of all terminal vertices jointly divide $c$. Each terminal whose shift is a power of two is either 3 or a Mersenne prime congruent to 7 modulo 24. A bound on these primes therefore bounds the number of terminals. Counting edges also bounds the number of vertices with two or more children.
2. The balance at primes congruent to 2 modulo 3 bounds, in terms of $c$, how many vertices fail either $s\equiv1\bmod3$ or odd $v_2(s+1)$. At a remaining vertex, a shift divisible by 8 implies $s\equiv7\bmod24$. After accounting for terminals, forks, core factors and these residue exceptions, all other vertices have a child $q$ with $s=2q-1$.
3. A chain of successive steps $s=2q-1$ cannot continue indefinitely from a fixed odd prime. For the starting prime $p$, the iterates are $1+2^j(p-1)$, and the residue modulo $p$ repeats. A later, larger term would be divisible by $p$.
4. The balanced product also gives a reciprocal gap after any fixed finite set of support primes. A uniform bound on the reciprocal contribution of all larger support primes then forces another prime in a bounded interval when $a$ is large. Iterating beyond the reach of each earlier binary chain forces new exceptions. This yields the effective exponent and prime cutoffs. A second Lean proof uses compactness and an infinite limiting support. [Proofs and replay results](FixedCoreForkArithmetic.zip)

## Infinite prime chains

For any infinite sequence of odd primes with $x_{j+1}+1=2^{k_j}x_j$ and $k_j\ge1$, the product of $1+1/x_j$ converges to an irrational real. It cannot furnish a rational limiting abundance even after multiplication by a fixed nonzero rational factor. Consequently every limiting support of completions with fixed $c$ and $a\to\infty$ differs from any one such chain at infinitely many primes. [Independent Mathlib-only proofs](PrimeRays.zip)

A further argument on paper shows that such a limiting support has infinitely many Mersenne terminals or contains at least two disjoint infinite chains of this form. With finitely many terminals, unique parents allow only finitely many mergers. The core can absorb only finitely many extra odd factors. The resulting pure chains account for all but finitely many vertices, and one chain alone would give an irrational product where the balance requires the rational value $2c/\sigma^*(c)$. [Argument and scope](LimitingSupport.md)

## Relation to Erdős 1052

The assigned hypothesis asks for a bound depending only on $c$ for the smaller of two distinct simple primes dividing the same successor, under additional conditions on the preceding fork. The finiteness theorem gives this bound on each family with a fixed cap $h$. Controlling families where the number of support primes congruent to 7 modulo 24 grows remains open. The unrestricted finiteness conjecture also remains open. Earlier results include Subbarao and Warren's fixed-component results and S. W. Graham's prime-chain argument for squarefree odd part. [Assigned hypothesis](https://lefttosolve.com/p/Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R1.H2) · [Literature comparison](Literature.md)

The finite audit in the archive gives additional restrictions in one fork case with $3\nmid c$. Among 4,420 odd powerful cores $c\le10^8$ coprime to 3, exactly 25 survive the tested necessary conditions for a fork with $t>c$ and a strict descendant congruent to 2 modulo 3. These are candidates. The census is reproducible in Python. The general order and congruence implications have Lean proofs in the archive. [Fork audit](ForkCases.md)

## Reproduction

The complete arithmetic archive contains all local source dependencies, source hashes, the finite census, and replay instructions for Lean 4.33.1 and the pinned FormalConjectures environment. The smaller prime-chain archive needs only the corresponding Mathlib environment. The research endpoint audits list only standard axioms. [Arithmetic archive](FixedCoreForkArithmetic.zip) · [Independent prime-chain archive](PrimeRays.zip)
