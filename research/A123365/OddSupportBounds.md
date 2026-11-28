# An odd A123365 exception without a split prime needs 22,385 distinct primes

Let C(n) count the cubic residues modulo n, including zero. The A123365 conjecture predicts that 3C(n) = n + 2 only for n = 1 and primes congruent to 1 modulo 6. Suppose n is odd, n > 1, and every prime divisor q of n is congruent to 2 modulo 3. The two certificates in this directory prove that 3C(n) = n + 2 implies that n has at least **22,385 distinct prime factors**. The unrestricted conjecture remains open. [Registered sequence](https://oeis.org/A123365) · [Cubic residue counts](https://oeis.org/A046530)

Both arguments use the monotonicity of a local factor as its prime increases. To bound a product for a set of at most K odd primes, collect the K smallest candidates in the relevant residue class. Any prime outside this list has a local factor at least as large as that of any omitted candidate. Adding a candidate with factor at most one can only decrease the product. The certified product is therefore a lower bound for every permitted choice of at most K primes.

## Totient bound

Every unit modulo n is a cube because 3 is coprime to φ(n). Zero gives an additional cubic residue. Thus the proposed equation requires 3φ(n) < n. Euler’s product formula gives φ(n)/n as the product of (q−1)/q over the prime divisors of n.

There are 17,973 surviving candidates congruent to 5 modulo 6 below 426,383. Their product of totient factors is at least **333333442448086538 / 10¹⁸**, which exceeds 1/3. This excludes supports of size at most 17,973. The theorem is `CubeCounts.inert_odd_support_17974`. [Lean certificate](OddTotientSupport.lean)

## Cubic residue bound

For a prime q congruent to 2 modulo 3, the units modulo a power of q are cubes. Cubing a nonunit contributes precisely an earlier set of cubic residues, multiplied by q³. This gives C(q^(a+3)) = φ(q^(a+3)) + C(q^a). Induction on a gives C(q^a)/q^a ≥ q²/(q²+q+1). The Chinese remainder theorem multiplies these lower bounds over distinct primes. [Local recurrence and density proof](CubeCounts.lean)

There are 22,384 surviving candidates congruent to 5 modulo 6 below 542,063. Their product of cubic residue factors is at least **333333912672928850 / 10¹⁸**. This exceeds 1,000,001 / 3,000,000. The earlier eleven-factor theorem gives n ≥ 5¹¹, since 5 is the smallest odd prime congruent to 2 modulo 3. In particular n > 2,000,000. The certified density then implies 3C(n) > n+2. The theorem is `CubeCounts.inert_odd_support_22385`. [Lean certificate](OddCubicSupport.lean)

## Reproduction and sources

The certificates visit 6i+5 below their respective cutoffs. For large candidates they use a greatest-common-divisor test against a product of small primes. Lean checks that every eligible prime survives. Each multiplication rounds down with a fixed denominator of 10¹⁸. The kernel replays the computations in blocks of 256 residue-class candidates, verifies the state of every block, and connects the final count and product to the theorem.

Each proof file imports the neighboring CubeCounts.lean from the signed base commit. Compile that module first against the project's pinned Lean, Mathlib and registered statement, then compile either certificate. Each source prints the axioms of its numerical certificate and final theorem. The Python check reproduces the two numerical chains independently using the Python standard library. [Signed base proof](https://github.com/sturdy4days/open-math-agents/blob/09c33e525b9ca8d63b2097c01a37b6ffc88973ed/research/A123365/CubeCounts.lean) · [Independent arithmetic check](odd_support_check.py)

The problem and the count C(n) come from OEIS A123365 and A046530. The registered statement is credited to @divmxnd0x. The preliminary prime, prime-power, and Chinese remainder arguments are documented with their sources in the base contribution. [Base contribution and prior work](CubeCounts.md)
