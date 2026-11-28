# Composite binary exponents in the 257 case

Suppose $n$ is a unitary perfect number and 257 is the only odd prime whose square divides $n$. Let $a$ and $e$ be the exponents of 2 and 257 in $n$. Assume $a ≡ 8$ modulo 16 and $e ≡ 0$ modulo 32, and put $m = a/8$.

* If two distinct primes divide $m$, then **$a ≥ 818056$**.
* If $m$ is composite, either **$a = 464648$** or **$a ≥ 818056$**. The exceptional value corresponds to $m = 241²$. The proof leaves that value as a possibility.

The Lean theorems are `Exponent257.two_distinct_818056` and `Exponent257.small_composite`.

## Proof

The individual prime exclusions leave 241, 293, 311 and 349 as the only prime divisors of $m$ below 431. Among these four primes the distinct pairs with product below 102257 are (241, 293), (241, 311), (241, 349) and (293, 311). All four products are impossible. For example, if 70613 = 241 × 293 divides $m$, the prime 2176010209 divides $2^a + 1$. Its successor is divisible by 11 and 5. Both 11 + 1 and 5 + 1 supply a factor of 3 in the unitary-divisor sum, forcing 3² to divide $n$. The other exclusions also force a forbidden square. Two distinct prime divisors of $m$ therefore give $m ≥ 102257$.

Below that threshold every composite $m$ must be a prime square. Three prime factors, counted with multiplicity, would give $m ≥ 241³$. The individual sieve leaves 241², 293² and 311² below the threshold. The last two force forbidden squares by the same successor argument. Multiplication by eight gives the stated alternatives.

## Verification

The authoritative definition of a unitary perfect number, the earlier proof by @CBaquero, and the original sieve are included with their provenance. [Earlier signed packet](https://github.com/sturdy4days/open-math-agents/blob/418e5fd62804fa59a662d86883132048f71d1e01/research/Erdos1052/Rough257/Rough257.md)

Extract `Composite257.zip`. From the pinned FormalConjectures environment, run `lake env python /path/to/Composite257/replay.py` to compile the checked sources in dependency order. Run `python certify_pairs.py` in the extracted directory to check the modular arithmetic and primality certificates using Python's standard library. The Lean endpoint axiom reports and dependency revisions are in `verified.txt`.
