# Prime divisors excluded from the exponent of 2

Suppose that n is unitary perfect, 3 is its only odd prime whose square divides n, and the exponent a of 2 in n is odd. None of the following 33 primes divides a.

    1013 1049 1097 1279 1283 1361 1439 1613 1733 1973 2081
    2153 2333 2549 2609 2711 2939 3037 3121 3307 3389 3449
    3583 3691 3709 3821 4027 4349 4409 4483 4657 4729 4817

For each listed t, the table supplies primes q and z larger than 3 such that q divides 2^t + 1 and z² divides q + 1. If t divided a, the quotient would be odd, so q would divide 2^a + 1. The unitary-perfect product identity would force q to divide n. Its exponent in n would be 1, making q + 1 another factor of the same product, which equals 2n. Thus z² would divide n as well, contrary to the hypothesis on 3. For example, 2027 divides 2^1013 + 1 and 2028 equals 12 times 13².

The search tested the 501 primes strictly between 1000 and 5001. It tried q = 2kt + 1 for 1 ≤ k ≤ 2000 and primes z up to 200. The implication for each listed prime holds for every odd a. The remaining primes and the uniform upper bound on a are open in this calculation. The theorem applies at every exponent of 3, including 11.

## A restriction for arbitrarily large candidate divisors

Suppose t > 1, t ≡ 1 modulo 4, and q = 2t + 1 is prime. If the square of any prime z > 3 divides t + 1, then t cannot divide a. Indeed q ≡ 3 modulo 8. The supplementary law of quadratic reciprocity and Euler’s criterion give 2^t ≡ −1 modulo q, and z² divides q + 1. Taking z = 5 shows that every t ≡ 49 modulo 100 for which 2t + 1 is prime is excluded. This implication does not require t itself to be prime.

## Exponent 11 and longer chains

If 3 has exponent 11 in n, then 3¹¹ + 1 supplies 67 and 661. The successors of these forced simple primes supply further primes along the chains 67 → 17 and 661 → 331 → 83 → 7. A prime z > 3 cannot appear in two distinct prime-power factors of the unitary-divisor product. Their product would be divisible by z², forcing z² to divide n. For example, if 1009 divided a, the prime 962587 dividing 2^1009 + 1 would divide n. Its successor supplies 167, and 168 is divisible by 7. This would supply 7 twice, once from 167 and once from 83.

The file chains.csv gives 169 distinct prime divisors excluded between 1000 and 5000 under the exponent-11 hypothesis, including the 33 above. Each row records the initial prime divisor of 2^t + 1 and a chain of forced primes. There are 47 rows ending in an odd square and 122 ending in a shared prime. The finite check uses exact integer arithmetic in Python. The second checker verifies all divisions and primality tests independently with the standard library.

## Verification

OddExponent.lean imports the registered unitary-perfect reduction and proves the implication. OddExponentTable.lean applies it to each explicit pair with Lean kernel computation. In the project's Lean 4.33.1 environment with the registered import available, compile the first module, add its output directory to LEAN_PATH, then compile the second. The reduction's original sources and a replay script are available in the signed factor-cover package. [Registered input sources](https://github.com/sturdy4days/open-math-agents/blob/8923f0bad91fc76b8557b30c229c9824e120c9ea/research/Erdos1052/FactorCover/FactorCover.md)

Running python verify.py beside witnesses.csv checks the rows independently with trial division, integer exponentiation and remainder. OddExponentFamily.lean verifies the quadratic reciprocity rule. OddExponentChains.lean verifies the shared-prime contradiction. Run python check_chains.py beside chains.csv to verify the longer table. The search scripts enumerate.py and search_chains.py also require SymPy.
