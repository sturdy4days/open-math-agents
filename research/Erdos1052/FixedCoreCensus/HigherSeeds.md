# Higher binary valuations and saturated odd cores

The fixed-core census through 100,000,000 leaves **351 of 7,857** odd powerful cores after the valuation, abundancy and binary-seed obstructions. Every core in the census excludes binary exponents a with 5 ≤ v₂(a) ≤ 19. The smaller bound on the prime pairs in the full general statement remains open.

## Higher Fermat divisors

Write j = v₂(a). Because a/2ʲ is odd, every prime divisor of Fⱼ = 2^(2ʲ)+1 divides 2ᵃ+1. A single verified prime divisor of each of F₈ through F₁₉ rules out every one of the 452 previously surviving cores for that value of j. All 5,424 exclusions follow from excess odd valuations. The computation uses recursive Lucas primality certificates, modular powers and exact factorizations of successors. The original eight-class census already excluded j = 5, 6 and 7.

| j | One sufficient prime divisor of Fⱼ |
|---:|---:|
| 8 | 1238926361552897 |
| 9 | 2424833 |
| 10 | 45592577 |
| 11 | 167988556341760475137 |
| 12 | 26017793 |
| 13 | 2710954639361 |
| 14 | 116928085873074369829035993834596371340386703423373313 |
| 15 | 1214251009 |
| 16 | 188981757975021318420037633 |
| 17 | 31065037602817 |
| 18 | 13631489 |
| 19 | 70525124609 |

Candidate factors come from the table compiled by Wilfrid Keller. The local certificate verifies every divisor used, so reproduction requires no network access. The calculation stops at j = 19 for the general cohort. [Fermat factoring status](http://www.prothsearch.com/fermat.html)

## The full allowance at 3

Let K be the cumulative supply of the fixed core and the shifts of all compulsory simple primes. Among the 452 candidates, 151 already use the entire allowance at 3. For c divisible by 3 this allowance is v₃(c), and otherwise it is one.

In such a completion, the binary exponent a must be even, since odd a would put a further factor of 3 in 2ᵃ+1. For even a the seed is 2 modulo 3 and has a prime factor q ≡ 2 modulo 3. If q lay outside c then it would have to be simple. A prime already in the compulsory closure has its single supplier and cannot occur again in the seed. A newly forced simple prime q would furnish an additional 3 through q+1. Therefore at least one such q must divide c with unspent q-adic allowance. In fact this argument applies to every prime factor of the seed that is 2 modulo 3.

For each eligible q, let k be the multiplicative order of 2 modulo q. Since 2ᵃ ≡ −1 modulo q and a is even, 4 divides k and a ≡ k/2 modulo k. This forces j = v₂(k)−1 and the entire divisor 2^(k/2)+1 of the binary seed. For all eligible core primes here q ≤ 10,000, hence j ≤ 12. No assumption on higher Fermat factorizations enters this last bound.

| Outcome for the 151 cores | 3 divides c | 3 does not divide c | Total |
|---|---:|---:|---:|
| No eligible donor order | 41 | 32 | 73 |
| All candidate valuations excluded | 25 | 3 | 28 |
| Some full-order branch survives | 26 | 24 | 50 |

This rules out 101 additional cores for every exponent. Of the 50 that retain a branch, 44 have only the donor 5 and require a ≡ 2 modulo 4. Three have only 17 and require a ≡ 4 modulo 8. Two allow either 5 or 17. One allows either 5 or 257, with the latter requiring a ≡ 8 modulo 16. The candidate orders for 29, 53, 101 and 173 each force additional prime factors of the binary seed that cannot all fit within the core allowances. The full-order calculation removes those branches. All 50 cores retain at least one of the listed possibilities.

## Reproduction

Run `python higher.py`, then `python saturation.py` and `python verify.py`. All require only the Python standard library. The higher-seed table starts from the 452 previously verified baseline survivors. When the parent `seeded.csv` is available, the independent verifier also checks its SHA-256 and reproduces the local baseline subset. For each of the 151 saturated cores, `saturated-cores.csv` lists the prime donors before and after checking their orders and mandatory seed factors. `order-branches.csv` gives the exact order, its surviving exponent progression, or the reason for its exclusion. `outcomes.csv` gives the witnessing excess valuation for each of the 5,424 new cases. The second implementation reconstructs each valuation witness from integer products and gcds, and checks each higher-seed exclusion again using only the single divisor in the table.
