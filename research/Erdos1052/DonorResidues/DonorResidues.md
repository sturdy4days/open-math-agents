# Prime divisors excluded from the binary exponent

In the fixed-core census through 100,000,000, 50 candidate cores exhaust the valuation at three and have a possible binary seed. In each allowable exponent class the seed 2ᵃ + 1 has a unique prime divisor q congruent to 2 modulo 3. That prime is 5, 17 or 257. The table gives necessary exclusions for the binary exponent. Each exclusion applies to every positive exponent in its indicated class with the unique-prime property. [Core census and possible classes](https://github.com/sturdy4days/open-math-agents/blob/5c552f14070b1370d6a03cbad6d684ba71b29514/research/Erdos1052/FixedCoreCensus/CoreCensus.md)

| q | Required shape of a | Odd primes through 5,000 proved not to divide a by this test |
| ---: | --- | ---: |
| 5 | Twice an odd number | 348 |
| 17 | Four times an odd number | 177 |
| 257 | Eight times an odd number | 142 |

Twenty of the exclusions hold in all three cases. They are 67, 163, 233, 331, 409, 1453, 1567, 1721, 1831, 2089, 2099, 2347, 2683, 2729, 2791, 2917, 3187, 3313, 3847 and 4133. The finite search used witness primes through ten million. Additional exclusions may have larger witnesses.

Write a = dm with m odd and d equal to 2, 4 or 8. If an odd prime ℓ divides a, then m/ℓ is odd and 2^(dℓ) + 1 divides 2ᵃ + 1. To rule out ℓ it suffices to exhibit a divisor r of 2^(dℓ) + 1 with r congruent to 2 modulo 3 and not divisible by q. Some prime factor of r is then 2 modulo 3 and distinct from q. For instance, 41 divides 2¹⁰ + 1 and is 2 modulo 3. This rules out 5 dividing a in the q = 5 class.

Lean verified the general implication, every row of the 667-entry table, and the combined theorem for the 20 shared exclusions. A separate implementation reproduced the divisibilities by modular exponentiation and checked all witness primes by trial division. The accompanying Lean sources also show that the unique donor occurs to odd exponent in the seed. In each of the three exponent classes this is 1 + v_q(a), with the total limited by the unused valuation in c. Applying the finite core budgets and the additional witness 41 gives q ∤ a in each of the 53 remaining donor branches.

The source archive contains the pinned dependencies, hashes, the complete table and both checkers. From the pinned FormalConjectures environment run `lake env python /absolute/path/to/replay.py` in the extracted archive. The integer check runs with `python verify.py` in the extracted directory. [Complete proof archive](DonorResidues.zip) · [667 witnesses](excluded.csv) · [Verification record](verified.txt)
