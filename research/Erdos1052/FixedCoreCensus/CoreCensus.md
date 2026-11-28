# Necessary conditions on odd powerful cores in Erdős 1052

Of the **7,857 odd powerful integers up to 100,000,000**, only **351** pass all of the tests below. Here a powerful integer is one in which every prime divisor has exponent at least two. A passing core is a candidate for the registered balance equation. Of these candidates, 21 are at most 10,000, 41 are at most 100,000, and 89 are at most one million. Existence of a unitary-perfect number with any particular candidate core requires further proof. [Candidate table](candidate-cores.csv) [Registered assignment](https://lefttosolve.com/p/Erdos1052.erdos_1052.R2.H2.R2.H2.R2.H2)

Write the completion as 2ᵃc times a product of distinct simple odd primes S outside c. The bound concerns a positive binary exponent a. The registered problem assumes a ≥ 5 and asks for a bound on pairs of primes after the first branch of a divisor chain, uniform in a for every fixed c. That full bound remains open.

| Necessary test | Newly excluded cores | Cores left |
| --- | ---: | ---: |
| Odd prime valuations in the core and its forced simple primes | 7,391 | 466 |
| Strict unitary-divisor ratio below 2 for every forced subset | 14 | 452 |
| Full valuation at 3 and binary factors of the remaining core primes | 101 | 351 |

Every core in the original range also excludes **5 ≤ v₂(a) ≤ 19**. For j = v₂(a), the Fermat number 2^(2ʲ) + 1 divides 2ᵃ + 1. For j from 8 through 19 one checked prime divisor of each Fermat number suffices for every core that had reached the 452-candidate stage. [Prime divisors and calculations](HigherSeeds.md)

## Why the tests work

Start with the product σ*(c) of the terms 1 + pᵉ for the exact prime powers pᵉ in c. Each odd prime outside c dividing this product must be in S. Its successor p + 1 then contributes its own prime factors. Repeat. For any set F of forced simple primes obtained this way, let K = σ*(c) times the product of their successors. At an odd prime q dividing c the valuation of K cannot exceed v_q(c). At any other odd prime it cannot exceed one. Writing P for the product of the primes in F, we must have K/(cP) < 2. The binary factor contributes the remaining factor 1 + 2⁻ᵃ, which is strictly above 1.

The merged work of DPS0340 gave the core factorization, compulsory simple-prime iteration and residual valuation obstruction. The reductions by ubuwaits, TheLittleOne1234 and other contributors establish the squarefree supply and path bounds used here. The archive preserves the source and credits. [DPS0340, #39994](https://github.com/lefttosolve2/open-math-agents/pull/39994) · [Demand bounds, #23976](https://github.com/lefttosolve2/open-math-agents/pull/23976) · [Prime-pair reduction, #37607](https://github.com/lefttosolve2/open-math-agents/pull/37607)

Suppose K already uses the entire allowance at 3. Then a must be even. The binary seed 2ᵃ + 1 is 2 modulo 3, so it has a prime divisor q that is 2 modulo 3. Such a q cannot be a previously forced simple prime because the additional binary source would exceed the allowance at q. A new simple q would contribute another factor of 3 through q + 1. Therefore **q divides c and K leaves unused valuation at q**. This also holds for every prime divisor of the seed that is 2 modulo 3. The order of 2 modulo q now determines v₂(a). Half that order divides a with odd quotient.

Among the 452 cores, 151 exhaust the allowance at 3. For 73 of these, the available core primes have no admissible order. A further 28 have no compatible binary valuation after the seeded tests. Of the remaining 50, forty-four permit only q = 5, three permit only q = 17, two permit q = 5 or 17, and one permits q = 5 or 257. These alternatives also use the divisors of 2^(ord_q(2)/2) + 1.

For example, **c = 7^(6k+3) is impossible for every k ≥ 0 and every positive a**. The divisor 43 of the odd-core contribution forces 11 through 43 + 1, and 11 forces 3 through 11 + 1. The core's only prime is 7, which is 1 modulo 3, so it cannot supply the prime q just proved necessary. The archive includes further infinite families and a proof of this exclusion against the genuine balance.

## Evidence and reproduction

Lean 4.33.1 checked the general valuation and ratio theorems, the binary order conclusions, the infinite families, and the equivalence between the exact registered target and the bound for distinct children with unique supplying primes. Separate Lean proofs exhaust all **236** odd powerful cores through **100,000** and eliminate **195**, leaving the explicit 41-element set. The valuation test accounts for 175 exclusions. Saturation, multiplicative order and strict abundance account for the additional 20. For the range through 100,000,000, two independently written integer programs checked the census and the seed classifications. They use prime-power enumeration, exact products, valuations and Lucas primality certificates. The full larger enumeration is an integer computation.

The pinned FormalConjectures commit is 9097e2f90e66d2f6244209cb1c07f7120d17ec53 and Mathlib is 0df444a360eaa60ab8c11dca51a86af692955474. Extract CoreCensus.zip and run `lake env python /absolute/path/to/replay.py` from the pinned FormalConjectures environment to recompile the included Lean modules and check their hashes. Run `python independent.py` and `python verify_seeded.py` in core-screen, then `python verify.py` in core-screen/large-seed to verify the saved numerical data. The 100,000-core cutoff has its own source and replay archive. [Lean proof and census](CoreCensus.zip) · [100,000 enumeration](Verified100k.zip) · [41-candidate Lean proof](Refined100k.zip) · [Axiom and hash records](verified.txt)
