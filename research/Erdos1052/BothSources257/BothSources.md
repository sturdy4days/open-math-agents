# Lower bounds for both unitary-divisor factors in the 257 case

Suppose n is unitary perfect and 257 is its only odd prime whose square divides n. Write a and e for the exponents of 2 and 257 in n. Assume a ≡ 8 modulo 16 and e ≡ 0 modulo 32. For an odd prime q other than 257 the two source factors obey these bounds.

| If q divides | Then q is at least |
| --- | ---: |
| 2^a + 1 | 2,071,393 |
| 257^e + 1 | 3,348,481 |

Consequently each odd prime q other than 257 that divides n and is below **2,071,393** has a unique simple prime supplier p. Its square does not divide n, q divides p + 1, and p ≥ 2q − 1. Here p is an odd prime other than 257 dividing n. The earlier common cutoff was 7,873. The uniform upper bound on a remains open. [Earlier common cutoff](https://github.com/lefttosolve2/open-math-agents/pull/43072)

## The second factor

The signed binary-factor proof establishes the first row and supplies the original 257 hypotheses, the lower bound on a, and the proof that 5 divides n. [Binary-factor proof](https://github.com/sturdy4days/open-math-agents/blob/be4f643d0ded0a23bbd00eb20c4a869f7049f003/research/Erdos1052/BinaryRoot257/BinaryRootBound.md)

Starting from 32 dividing e, exact divisibility witnesses rule out the five possible powers of 2 in e from 2⁵ to 2⁹. The corresponding initial primes dividing 257^e + 1 would be 65537, 769, 7681, 25601 or 40961. The first successor is divisible by 9. The other cases each force a prime distinct from 5 whose successor is divisible by 3, even though 5 already supplies 3. Thus 1024 divides e. These small exponent exclusions have been studied in earlier desk work, including the valuation computations credited to @jakearlen879 and @i-kacba.

If an ordinary odd q divides 257^e + 1, the element 257^(e/1024) modulo q has order 2048. Hence 2048 divides q − 1. Also q is 1 modulo 3 by the existing supplier 5, so q = 6144j + 1. Below 3,348,481 there are 544 possible positive indices. Exact factors rule out 430 composite candidates. Among the prime candidates, 47 lead to forbidden squares and 66 lead to two distinct suppliers of the same odd prime. The remaining q is 1,038,337. Here 257^(1024·507) is 1 modulo q. Since 507 is odd and 1024 divides e, this excludes 257^e ≡ −1 modulo q.

For the supplier conclusion, q divides the product of all unitary-divisor factors since it divides n. The two displayed cutoffs remove the factors belonging to 2 and 257. Every other prime p dividing n occurs to exponent one. Two different suppliers of q would force q² to divide n. Finally both 2 and q divide p + 1, giving 2q ≤ p + 1.

## Replay

The archive contains the full Lean dependency list, hashes, the 544-row witness file, and the independent Python checker. From the pinned FormalConjectures environment, run lake env python /path/to/BothSources/replay.py. Run python verify_core.py and python verify_seed_screen.py in the extracted directory to reproduce the two finite calculations with standard-library integer arithmetic. The theorem names and axiom reports are recorded in verified.txt.
