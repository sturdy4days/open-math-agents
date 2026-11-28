# Seed constraints for the two repeated odd primes 3 and 17

Let n be unitary perfect, with precisely two repeated odd primes and with 3 occurring to exponent two. The earlier reduction shows that the other repeated odd prime is 17. Write a and f for the exponents of 2 and 17. The following restrictions hold for every n in this family and for the corresponding registered exponent set at the odd powerful core 9·17^f. [Prior support, exponent and registration results](../SeventeenSupport/SeventeenSupport.md)

* The binary exponent satisfies **a ≥ 1004**. Each of the 52 odd primes through 241 is excluded from a. The certificates also exclude 257, 263, 269, 271, 277, 281, 283, 293, 311 and 313, giving 62 exclusions in all.
* The product **(2^a + 1)(17^f + 1) is squarefree**. Its two factors are therefore squarefree and coprime. Also gcd(a, 2^a + 1) = 1 and gcd(f, 17^f + 1) = 2.
* For every prime ℓ > 17 there is a prime r > ℓ dividing 16^ℓ + 1 such that **ℓ and r cannot both divide a**. In particular, for every cutoff B there exist primes B < ℓ < r such that 4ℓr is excluded for all f ≥ 2. This integer is 4 modulo 8 and every odd prime divisor exceeds B.
* For any positive modulus M and any c ≡ 4 modulo 8, the residue class c modulo M contains a whole arithmetic progression of impossible exponents. Every member of this progression is 4 modulo 8 and is ruled out for every f ≥ 2.
* The same type of obstruction also acts on f. Fix h ≥ 0, M > 0 and an odd c. There are positive x and T such that every odd part u = x + Tk is congruent to c modulo M, while f = 2^h u is impossible for every a. In particular these progressions keep the two-adic valuation of f equal to h.

The registered finiteness question for the remaining core stays open. The lower bound 1004 records a necessary condition. Existence at 1004 remains open.

## Proofs

The unitary-divisor identity bounds the combined valuation of the two seed factors at each ordinary odd prime by one. At 17, the previous restriction 17 ∤ a and the period of 2 modulo 289 give 17² ∤ 2^a + 1. The factor 17^f + 1 is divisible by 2 exactly once. These facts give squarefreeness of the entire product. If an odd prime r divides both an exponent a and x^a + 1, write a = rk. Fermat's theorem gives r | x^k + 1. Lifting the exponent gives r² | x^a + 1. This proves the stated exponent gcds.

For a prime ℓ > 17, the cofactor (16^ℓ + 1)/17 exceeds one. Lifting at 17 shows that it is coprime to 17. Let r be any prime dividing it. The order of 16 modulo r divides 2ℓ and r − 1. If r ≤ ℓ, this order divides 2. Since ℓ is odd we would have 16 ≡ −1 modulo r, implying r = 17. This proves r > ℓ. If ℓ divides an eligible a, then a/(4ℓ) is odd, so r divides 2^a + 1. The gcd condition precludes r | a. Choosing both primes greater than 8M permits the Chinese remainder theorem to impose their divisibility while keeping the prescribed residue modulo 8M. The primitive-factor argument in PrimitiveFactor.lean works for every base b ≥ 2 for which b + 1 is prime. [General primitive-factor lemma](PrimitiveFactor.lean)

For the exponent of 17, take b = 17^(2^h) and a prime ℓ larger than b + 1 and 2M. An alternating geometric sum shows that (b^ℓ + 1)/(b + 1) is congruent to ℓ modulo every prime dividing b + 1. Thus every prime r dividing the cofactor is coprime to b + 1. The order argument gives 2ℓ | r − 1. The Chinese remainder theorem produces odd u divisible by both ℓ and r in the requested residue class. Since u/ℓ is odd, r divides b^u + 1. The lifting lemma forces r² | b^u + 1, contradicting the squarefreeness of 17^f + 1. [Primitive divisor at any base](PrimitiveAnyBase.lean) · [Secondary-exponent theorem](SecondExponent.lean)

For each tested odd prime t dividing a, the residue a ≡ 4 modulo 8 forces 2^(4t) + 1 to divide 2^a + 1. The finite certificates either find a divisor of the wrong residue, force a forbidden prime directly, or find one in a successor p + 1. One example is 91,185,761 dividing 2^844 + 1 at t = 211. This divisor is odd, is 2 modulo 3, and is coprime to 17. Previously forced primes account for the available factor of 3 in the simple-prime successors. A seed divisor with this residue would introduce another. Fifty-five explicit witnesses extend the seven previously proved exclusions. The independent verifier uses exact integer division and recursive Lucas primality checks. FactorDB supplied candidate divisors. [FactorDB](https://factordb.com/)

## Reproduction

Unpack SeedConstraints.zip and run the command below from the pinned formal-conjectures checkout at 9097e2f90e66d2f6244209cb1c07f7120d17ec53, using Lean 4.33.1 and mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

    lake env python /path/to/SeedConstraints/replay.py

The archive contains the numbered Erdős problem, the original first reduction by @adammcarter, earlier forest and support lemmas, all finite witnesses, and the arithmetic for the infinite family. The two authentic endpoints are BinarySeed.registered_seed_results and BinarySeed.genuine_seed_results. The progression theorems are BinarySeed.registered_excluded_progression for the binary exponent and BinarySeed.registered_secondary_progression for the exponent of 17. [Source archive](SeedConstraints.zip) · [Verification record](verified.txt)
