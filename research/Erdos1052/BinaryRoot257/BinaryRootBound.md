# Every ordinary binary seed prime in the 257 case exceeds two million

Suppose n is unitary perfect, 257 is the only odd prime whose square divides n, e is the exponent of 257, and a is the exponent of 2. Assume 32 divides e and a ≡ 8 modulo 16. Then every prime q other than 257 dividing 2^a + 1 satisfies

    q ≥ 2,071,393.

The bound applies to each prime divisor individually. A uniform upper bound on a remains open. This strengthens the previous common cutoff of 7,873 on the binary side of the unitary-divisor product. [Earlier reduction](https://github.com/lefttosolve2/open-math-agents/pull/43072)

## Arithmetic argument

Write m = a/8. Each prime factor of m is at least 241. The multiplicative order of 2 modulo q is 16k for an integer k > 1 dividing m. The order argument and Euler's criterion from @CBaquero's reduction give 32k dividing q − 1. In particular k is at least 241 and is coprime to 3. The prime 5 divides n by @Tomabana's support argument. If q were 2 modulo 3, the two distinct simple primes 5 and q would both supply 3 in the unitary-divisor product, forcing 3² to divide n. Thus q is 1 modulo 3 and 96k divides q − 1. [Prime-factor lower bounds](https://github.com/sturdy4days/open-math-agents/blob/418e5fd62804fa59a662d86883132048f71d1e01/research/Erdos1052/Rough257/Rough257.md) · [Earlier support argument](https://github.com/lefttosolve2/open-math-agents/pull/42597)

For q below the claimed cutoff, write q = 96kd + 1. Then kd ≤ 21576, d ≤ 89, and no prime below 241 can divide k. Moreover q divides 2^(8k) + 1 by the exact order. Enumerating those integer conditions leaves 124 triples (q,k,d). The successor of any simple prime p dividing n contributes p + 1 to the unitary-divisor product. Following the recorded prime divisors of these successors yields 50 odd-square contradictions and 74 contradictions from distinct parents supplying the same odd prime other than 257.

For one example, q = 151969 has k = 1583 and d = 1. The source certificate records the full chain for this case and for each of the other 123 triples. The first arithmetic candidate that passes the tested restrictions is q = 2071393 with k = 21577 and d = 1. The argument establishes a necessary lower bound.

## Verification

The JSON witness table records both paths or the final square for every triple. The standard-library script verify_seed_screen.py recomputes the entire modular search, tests the prime divisors, and verifies every edge and obstruction. The Lean sources prove the finite arithmetic with repeated squaring and check each successor chain from the registered unitary-perfect predicate. The input results and their upstream sources are credited in the archive. 
