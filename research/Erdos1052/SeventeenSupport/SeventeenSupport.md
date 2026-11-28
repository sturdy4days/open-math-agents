# Necessary prime divisors for the remaining core with 3² and 17

Suppose that a unitary perfect integer has exactly two repeated odd prime divisors, one of them 3 with exponent two. The other prime must be 17 by the previous reduction. Write `a` for the exponent of 2 and `f` for the exponent of 17. The new necessary conditions are

- 13, 43, 61 and 67 all divide the integer, alongside the previously forced 7, 11 and 31.
- The exponent `a` is at least 92, is 4 modulo 8 and has no prime divisor among 3, 5, 7, 11, 13, 17 and 19.
- The exponent `f` is a multiple of 512. Its two-adic valuation also avoids 11, 12 and 13.

The first statement concerns the prime support of the integer itself. The last two apply directly to the registered exponent set at every odd powerful core of the form 9·17^f with f≥2. The existence of an integer on this remaining branch and the registered finiteness question remain open. [Previous reduction](../OnlySeventeen/OnlySeventeen.md)

## Four compulsory primes

Let S consist of the simple primes other than the forced 5. After accounting for 3² and 5, the remaining unitary divisor equation is


**(1 + 2⁻ᵃ)(1 + 17⁻ᶠ) ∏_{p ∈ S} (1 + 1/p) = 3/2.**

The prime 11 spends the single available factor of 3 through 11+1. Every other member of S is 1 modulo 3. No successor p+1 is a multiple of 5. Each ordinary prime r>5 other than 17 can occur in at most one successor, with multiplicity one. To test whether a candidate prime can be missing, we also remove all parents whose successor would force the missing prime. As each compulsory prime is established, its successor reserves an additional prime. For example, 13+1 reserves 7 and 43+1 reserves 11.

For each of the four tests, assign a rational factor P(r)≥1 to each possible child. The finite tables verify (1+1/p)P(p)≤P(r) when r is the greatest ordinary prime divisor of p+1. The universal upper estimate P(p)≤p/(p−1) covers large indices. The child map is injective, so cancellation bounds the whole product by a product over terminal primes. Except for the possible terminal 11, all terminal successors are of the form 2^(i+1)·17^j. The checker rounds each finite multiplication upwards on a grid of 13 by 7 cells and uses the geometric tail bound for all other cells.

| Supposed missing prime | Upward-rounded box product at scale 10⁸ |
|---:|---:|
| 13 | 127028969 |
| 43 | 135963762 |
| 61 | 133699328 |
| 67 | 133810414 |

In every row the resulting upper bound on the ordinary product, including 11 and the tail, is at most 1498/1000. Even after multiplying by the two seed factors at a≥12 and f≥4, this is strictly smaller than 3/2. The contradictions prove the four divisibilities in order.

## Restrictions on both exponents

For each of the seven forbidden odd divisors t of a, the congruence a≡4 modulo 8 would force 2^(4t)+1 to divide 2^a+1. A certified prime divisor of that seed either overspends an ordinary-prime valuation or forces a short chain with a second contribution to the exhausted three-adic budget or a forbidden factor of 5. Checking the remaining congruence classes below 92 gives a≥92.

For f, an odd divisor z of 17^k+1 with z≡2 modulo 3 has some prime divisor r≡2 modulo 3. If f≡k modulo 2k, then r divides 17^f+1. The prime r cannot be 5 by the valuation equation, 11 by the quadratic residues modulo 11, or 17 by reduction modulo 17. Thus r and 11 would each spend a factor of 3. The following four divisor certificates use integer division only and do not require proving the listed z prime.

| k | z dividing 17^k+1 |
|---:|---:|
| 256 | 416420137483480695801857 |
| 2048 | 52556480513 |
| 4096 | 4169729 |
| 8192 | 65537 |

The divisor candidates came from FactorDB and are independently checked in Lean. The first row, together with the previous 256-divisibility, gives the consecutive improvement to 512. [FactorDB input for the first row](https://factordb.com/index.php?query=17%5E256%2B1)

## Replay

Use Lean 4.33.1 on PATH with the registered formalization and its pinned mathlib on LEAN_PATH. Run `python replay.py` from this directory. The replay builds this certificate and its signed source ancestors in a fresh temporary directory. The main endpoints are `UnitChain.unitary_support`, `UnitChain.registered_binary_restrictions` and `UnitChain.registered_seventeen_restrictions`. Standard-axiom reports are included as Lean commands.
