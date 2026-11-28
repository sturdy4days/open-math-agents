# An explicit lower bound for even moduli

If a positive even n has exactly (n+2)/3 distinct cubes modulo n, then **n ≥ 1,139,018,456,720,846,572,202,801,088,400**. In particular no even n through 10³⁰ satisfies that equation. The unrestricted conjecture remains open. [OEIS A123365](https://oeis.org/A123365)

The earlier classification shows that n has at least eleven distinct prime divisors, all congruent to 2 modulo 3. Every one occurs at least squared, and the exponent of 2 is at least four. The ten smallest eligible odd primes are 5, 11, 17, 23, 29, 41, 47, 53, 59 and 71. Thus n is at least 16 times the square of their product. The Lean proof checks the list of primes below 71, the product comparison for every eligible set, and the exponents in the prime factorization of n. [Classification and dependency](https://github.com/sturdy4days/open-math-agents/blob/09c33e525b9ca8d63b2097c01a37b6ffc88973ed/research/A123365/CubeCounts.lean)

To replay, compile CubeCounts.lean against the registered problem module and compile EvenModuli.lean with CubeCounts.olean on the Lean import path.
