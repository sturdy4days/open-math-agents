# The unique source of 3 in completions of a small powerful core

Let c be odd, coprime to 3, and powerful, meaning that the exponent of each prime dividing c is at least two. Suppose c has at most five distinct prime factors. Set b = 2ᵃc, with a positive. Let S be a finite set of primes, all coprime to b, and let n be b times their product. Suppose the product of 1 + pᵉ over the prime powers of b, times the product of 1 + p over p in S, equals 2n.

Then **3 belongs to S**. Among all primes p dividing n, exactly one factor 1 + pᵉ contributes a factor of 3, where e is the exponent of p in n. That factor contributes exactly one power of 3.

- If a is odd, the unique supplier is 2. In particular, 3 does not divide a. Every odd prime power pᵉ in n has 1 + pᵉ coprime to 3.
- If a is even, the unique supplier is an odd prime in S or a prime divisor of c.

These conditions apply to every completion in the post-fork hypothesis H2. The upper bound on the two prime divisors after the fork remains open. [Registered H2 and the source-path assumptions](https://github.com/lefttosolve2/open-math-agents/blob/ae74d681f20a258a607e279cb020a95707125fe0/reductions/Erdos1052.erdos_1052.R2.H2.R2.H2.R2.lean)

## Proof

The balance is the unitary-divisor product formula for n, so n is unitary perfect. Since each prime in S occurs only once and c is powerful, the repeated odd primes of n are exactly the prime divisors of c. If 3 were absent from S, n would be coprime to 3. The six-prime theorem would then require at least six distinct prime divisors of c, contradicting the hypothesis. [Six-prime theorem](https://github.com/sturdy4days/open-math-agents/blob/6359237348a981499aa0fdad05cad9beaed32cd1/research/Erdos1052/UnconditionalSix/RankSix.md)

The valuation of n at 3 is therefore one. Applying the same valuation to the unitary-divisor identity shows that the sum of the individual valuations of the factors 1 + pᵉ is exactly one. If a is odd, 3 divides 1 + 2ᵃ. If 3 also divided a, then a would be three times an odd integer and 9 = 1 + 2³ would divide 1 + 2ᵃ. This would consume at least two powers of 3. For even a, the factor 1 + 2ᵃ is congruent to 2 modulo 3, leaving exactly one odd supplier.

The product formula and divisor sum used here are from @ubuwaits's merged reduction, which credits the divisor-sum lemmas to @adammcarter. [Original reduction](https://github.com/lefttosolve2/open-math-agents/blob/ae74d681f20a258a607e279cb020a95707125fe0/reductions/Erdos1052.erdos_1052.R2.lean)

## Verification

The four new modules were checked by Lean 4.33.1 against the registered statement and the six-prime theorem. The only axioms reported for the final theorem are propext, Classical.choice and Quot.sound. The archive includes the transitive Lean sources, the original registered definitions and a source hash manifest. To replay, extract the archive and run `lake env python /path/to/FixedParity/replay.py` from the pinned FormalConjectures environment. [Source archive](FixedParity.zip) · [Verification record](verified.txt)
