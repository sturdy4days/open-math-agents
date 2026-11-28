# Prime divisors of the odd part of the binary exponent in the 257 case

Suppose that n is unitary perfect and 257 is its only odd prime whose square divides n. Write a for the exponent of 2, e for the exponent of 257, and m = a/8. In the registered case a ≡ 8 modulo 16 and e ≡ 0 modulo 32, we obtain the following bounds.

- Every prime divisor of m is at least 241. Thus a is at least **1928**.
- If m is composite, a is at least **464648**.
- The only possible prime divisors of m below 409 are **241, 293, 311 and 349**. In particular, if m has at least two different prime divisors, then a is at least **564904**.

The first two bounds are the theorem Exponent257.actual_lower. The four-candidate statement is Exponent257.four_possible. The last bound is Exponent257.two_distinct_lower. The results are necessary conditions. The existence of a uniform upper bound on a is open.

## How the exclusions work

The starting point is @CBaquero’s proof that m has no prime divisor smaller than 151 and a ≥ 1208. The archive contains its full subproof through restrict_exponent from commit 8cad6e7e7d3d750f24f0a7e7c040834aeada3161. The imported earlier project module contains the original unitary-divisor balance. [Earlier reduction and attribution](https://github.com/lefttosolve2/open-math-agents/pull/43072)

For each candidate t dividing m, the quotient m/t is odd. Thus every odd prime q dividing 2^(8t) + 1 divides 2^a + 1 and must divide n. If q differs from 257, it has exponent one, so the odd prime divisors of q + 1 must also divide n. A square in a successor, or two distinct prime-power factors of the unitary-divisor product that supply the same odd prime other than 257, produces a forbidden square divisor of n.

For example, at t = 151 the prime 53058511043237064262021661839681 divides 2^1208 + 1. Its successor is divisible by 609912029. The successor of 609912029 is divisible by both 5 and 3, and 5 + 1 is also divisible by 3. This forces 3² to divide n. Recursive Lucas certificates verify the large primes, and integer equalities verify every edge. FactorDB supplied candidate factors. The repeated-squaring implementation credits @MrSeizy’s Erdős 985 reduction. [FactorDB](https://factordb.com/)

The separate theorem Exponent257.exclude_58 excludes 58 primes between 151 and 1000 from m. Exponent257.excluded_range excludes 30 of the 34 primes between 199 and 401. Both tables and the five initial large-factor exclusions apply to every e under the 257 and a hypotheses. The threshold 1928 uses the registered assumption on e to invoke the earlier theorem.

## Replay

Rough257.zip includes the original registered definitions, all Lean sources in dependency order, SHA-256 hashes, and the independent integer checks. From the pinned FormalConjectures Lake environment, extract the archive and run lake env python /path/to/Rough257/replay.py. The toolchain is Lean 4.33.1. Run python check_scout.py and python verify_range.py in the extracted directory to check the two witness tables independently. The endpoint axiom reports appear in verified.txt.
