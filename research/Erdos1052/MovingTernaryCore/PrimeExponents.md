# Prime factors forced by the exponent of 3

Suppose `n` is unitary perfect and 3 is its only odd prime factor of exponent at least two. Write `e` for the exponent of 3 and `a` for the exponent of 2. The assignment asks for a uniform upper bound on `e` subject to a finite residue sieve. The following results constrain the prime factors of `n` for an unrestricted binary exponent. The upper bound on `e` remains open. [Assigned statement](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H1)

## A forced second prime through an explicit range

For every prime `41 ≤ e < 2^1024`, some odd prime `q` dividing `T=(3^e+1)/4` has `q+1` divisible by an odd prime `r`. Both `q` and `r` divide `n` exactly once. The prime `r` differs from 3 and from `q`, and does not divide any part of `T`. This is the theorem `MersenneFinite.forced_secondary_prime`.

For odd `e`, the divisor `T` is odd and squarefree. Each of its prime factors `q` is 1 modulo 3. For prime `e≥5`, it also satisfies `6e ∣ q−1`. If every such `q` were a Mersenne prime, writing `q+1=2^k` would give `2(e−1)^2 ≤ q+1`. Indeed `k` is odd and `e` must divide one of `2^((k−1)/2)−1` and `2^((k−1)/2)+1`. Each factor of `T` is then congruent to −1 modulo the same large power of two. Lifting the exponent rules out the positive sign for the product and forces `3^e ≡ −5` modulo `2^(h+2)` with `h=⌈log₂(2(e−1)^2)⌉`. In particular two prime exponents `e<f` with all prime divisors of their respective `T` Mersenne must satisfy `f ≥ e+2(e−1)^2`.

Eight modular witnesses exclude this configuration throughout the stated interval. The replay checks each witness by repeated squaring. It then uses the unitary divisor identity to transfer `r` from `q+1` into `n`. Each prime in `T` already receives its full multiplicity from `3^e+1`, so `r` must lie outside `T`. Sources include `QuadraticSpacing.lean`, `HenselTable.lean` and `FiniteUnitaryDescent.lean` in the archive.

## The contribution of the odd primes dividing the ternary factor

For prime `e≥41`, the reciprocal sum of the odd primes dividing `3^e+1` is less than `1/51`. Their product of factors `1+1/q` is less than `51/50`. Consequently the remaining prime-power factors of `n` have combined unitary divisor sum divided by their product greater than `100/51`. The bound comes from placing the primes in the progression `1 mod 6e` and bounding their number by `e−1`. See `SeedEuler.lean` and `ComplementEuler.lean`.

For fixed `d>0` and odd primes `ℓ` tending to infinity, the product for `3^(dℓ)+1` tends to the corresponding product for `3^d+1`. For odd exponents whose least prime factor tends to infinity, the product tends to 1 if the number of distinct prime divisors of the exponent is little-o of the square root of its least prime factor. The multiplicities of those divisors are unrestricted. See `GrowingRank.lean`.

## A limit as both exponents grow

For a balanced set `S` of simple odd prime factors, the sum of `1/(p+1)` over `p` in `S` above `4^K` is at most `64·2^(−K)`. The estimate is uniform in both `a` and `e`. Every terminal of the divisibility relation on `S` has `p+1=2^i·3^j`. Distinct terminals give distinct pairs. Summing the bounds over those pairs gives the uniform estimate.

If both exponents tend to infinity along a sequence of balanced sets, a subsequence has an infinite set of limiting primes whose product of `1+1/p` equals exactly 2. A limiting prime is one that belongs to every sufficiently late set in the subsequence. This conditional result follows from the uniform estimate and the divisor identity. See `SmoothTail.lean` and `MovingCoreLimit.lean`.
