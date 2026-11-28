# Two preimages of Euler’s totient through 10¹⁰¹⁹

If exactly two natural numbers have the same Euler totient, they are an odd integer and its double whenever **the smaller preimage or the common totient is at most 10^1019**. The unrestricted assertion remains open. [A271983](https://oeis.org/A271983) · [Jianing Song’s doubling formulation](https://oeis.org/A007366)

For every positive integer N, at most **3⌊N/10^1019⌋** distinct totient values up to N can have an exceptional pair of two even preimages. The same bound applies to the number of distinct smaller preimages up to N in such pairs. At most **6⌊N/10^1019⌋** positive inputs up to N can belong to either side of an exceptional pair, including inputs whose partner exceeds N.

## How a second preimage restricts the prime squares

Suppose the preimages are x and y, with 0 < x < y. If either is odd, so is the smaller one, because an odd integer and its double have the same totient. Suppose both are even. Then 4 divides each. Otherwise halving an integer congruent to 2 modulo 4 would produce an odd third preimage.

For a prime p, define rad(p−1) as the product of the distinct prime divisors of p−1. When (p−1)rad(p−1) divides x, the usual prime-square substitution can be applied. If p² fails to divide x, replacing the factor p by p−1 or conversely produces a different integer with the same totient. This must be y. Consequently the two preimages are precisely (p−1)t and pt for t = gcd(x,y). The pair determines p uniquely, as y/gcd(x,y). The same identification holds for a substitution applied on either side.

The classical rules test primes 6k+1, and either 12k+1 or 18k+1 depending on whether 27 divides x. Here 36 divides x, k is coprime to 6, and k² divides x. The 12k+1 insertion needs a separate argument. In the branch with 27 not dividing x, replacing 18ku by (12k+1)u when this prime is missing would produce a second preimage indivisible by 3. At such a preimage the reduced ratio must be either 2:1 or 3:2, whereas the two proposed preimages have larger-to-smaller ratio strictly between 1 and 3/2. The prime must therefore be present. If its square is absent, the ordinary removal identifies p from the reduced ratio as above. The classical substitutions appear in the work of Carmichael, Klee, Schlafly and Wagon, and Ford. [Schlafly and Wagon (1994)](https://doi.org/10.1090/S0025-5718-1994-1226815-3) · [Ford, section 7.3](https://www.ford126.web.illinois.edu/wwwpapers/totients.pdf)

## Three divisors suffice

Test the classical prime squares at the smaller preimage. Divisibility by 4 makes 3² the first square to test. Every subsequent classical prime is 1 modulo 3. If all applicable squares occur, one of the two classical trees forces its full product to divide x. They use the same two trees whose certificates were checked in the factor-two problem. [Prime trees for A074987](https://github.com/sturdy4days/open-math-agents/blob/7566a291edc69d2cbd9e219b70f59b7856f29924/research/A074987/prime-tree-1000.json)

Otherwise the missing square identifies an odd prime p which equals 3 or is 1 modulo 3. The larger preimage is pt. Since 4 divides this preimage, 4 divides t, and the smaller preimage (p−1)t is divisible by 8. Now take an odd k with k² dividing x. With 4 dividing x the ordinary substitution is available for a prime 2k+1. With 8 dividing x it is also available for a prime 4k+1. Begin with 5 and propagate a separate tree of 32 primes including 11 and 23. Every prime in this tree is 2 modulo 3. None can equal the prime already identified by the pair, so every one of their squares divides x.

| Forced divisor of x | Digits of the divisor | Digits of its totient |
| --- | ---: | ---: |
| Classical tree for 27 not dividing x | 1,020 | 1,020 |
| Classical tree for 27 dividing x | 1,026 | 1,026 |
| Tree starting at 5 | 1,044 | 1,043 |

If d divides positive x, then φ(d) divides φ(x). Thus one of three explicit numbers divides the smaller preimage, and one of their three explicit totients divides its common totient. All six numbers exceed 10^1019. Counting their multiples gives the two bounds for every N.

The companion `PrimeSquarePairs.lean` compiles against the registered statement module and the project’s pinned Mathlib. Each prime has an embedded Lucas certificate or a direct kernel primality check. Lean verifies the coprime products and computes their totients from their prime-square factors. The theorem `PairRange.doubling_below_bound` states the bounded doubling result in either argument order.

Running `python generate_prime_square_trees.py` with SymPy installed reproduces `PrimeSquareTrees.json`, which lists every factorization used to generate a new prime and the three final products and totients.
