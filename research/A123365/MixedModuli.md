# The remaining case with one prime congruent to 1 modulo 3

Let C(n) count the cubic residues modulo n, including zero. Suppose p is a prime congruent to 1 modulo 3 and r is positive and coprime to p. Then 3C(pr)=pr+2 holds exactly when there exists an integer u≥0 satisfying both equalities

    r = (p+2)u+1
    C(r) = pu+1.

In particular, each fixed r>1 admits at most one such p. The equalities show that C(r)−1 is a multiple of p and r−1 is a multiple of p+2. They follow by the Chinese remainder theorem and 3C(p)=p+2. Their difference gives 2u=r−C(r), which determines u from r. The signed base proof shows that in any composite solution containing p, the other primes are all congruent to 2 modulo 3 and all occur at least squared. [Base proof](https://github.com/sturdy4days/open-math-agents/blob/09c33e525b9ca8d63b2097c01a37b6ffc88973ed/research/A123365/CubeCounts.md)

At most one prime divisor of r can be smaller than p. For any two distinct such primes q,s, the modulus pq²s² divides pr. Projection to that divisor and the independent cube counts modulo the three coprime factors give 3C(pq²s²) ≤ pq²s². This density bound excludes all its multiples. Thus any counterexample with a split prime would have nearly all of its other prime factors larger than p. [OEIS A123365](https://oeis.org/A123365)

MixedModuli.lean imports the published CubeCounts module and checks the parametrization, uniqueness and restriction on smaller primes. The unrestricted conjecture remains open.
