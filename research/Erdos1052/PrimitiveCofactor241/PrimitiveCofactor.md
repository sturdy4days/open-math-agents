# Two large prime factors in the first surviving exponent case

Let n be unitary perfect and assume 257 is its only repeated odd prime. Let a be the exponent of 2 in n, with a ≡ 8 modulo 16. Assume 5 divides n and 241 divides a/8. Define

    C = (2^1928 + 1)/257.

C is a squarefree divisor of n. It has between 2 and 59 prime factors, and each is greater than 6,064,963,585. For every prime q dividing C, the multiplicative order of 2 modulo q is exactly 3856. In particular, the same binary source forces at least two distinct large prime divisors of n. The integer C has 578 digits.

## Proof

1. Since a/8 is odd, the divisibility by 241 gives 2^1928+1 dividing 2^a+1. The registered unitary-perfect product formula gives C dividing n. Integer arithmetic verifies C is coprime to 2 and 257, so every prime factor of C occurs once in n.
2. A base-3 Fermat test proves C is composite. The Lean certificate uses repeated squaring in modular arithmetic. Its squarefree factorization therefore contains at least two distinct primes.
3. The order of 2 at each q dividing C is 16k for k>1 dividing 241, so k=241. Euler’s criterion strengthens this to 32·241 dividing q−1. Since 5 already supplies 3 in the unitary-perfect product and no other simple prime can also supply 3, q is 1 modulo 3. Thus q is 1 modulo 23,136.
4. The division test checks that none of the first 262,144 positive candidates q=1+23,136k divides 2^1928+1. The candidate at the end is 6,064,963,585. The proof subdivides the interval, and Lean checks the remainders in its kernel. Since 6,064,963,586^60 exceeds C, at most 59 prime factors can occur.

The proof of the initial order shape and its doubling comes from @CBaquero’s PR #43072. The simple-prime congruence uses Exponent257.simple_mod_three. The cutoff can be independently reproduced by running python verify_cut.py 262144.

## Replay

Extract PrimitiveCofactor.zip in the pinned FormalConjectures Lake environment and run the command below. The script verifies the source hashes and rebuilds all 15 Lean files in a fresh directory. The theorem Primitive241.profile18 imports the registered definition of a unitary-perfect number. The Lean 4.33.1 audit lists only propext, Classical.choice and Quot.sound. [Earlier exponent bound and pinned environment](https://github.com/sturdy4days/open-math-agents/blob/418e5fd62804fa59a662d86883132048f71d1e01/research/Erdos1052/Rough257/Rough257.md)

    lake env python /path/to/PrimitiveCofactor/replay.py
