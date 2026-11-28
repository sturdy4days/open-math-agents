# Only 17 can accompany 3² as a repeated odd prime

Let \(n\) be unitary perfect, with \(v_3(n)=2\) and exactly one other repeated odd prime \(q\). Write \(a=v_2(n)\) and \(f=v_q(n)\). Then
\[
 q=17,\qquad a\ge12,\qquad a\equiv4\pmod8,\qquad 256\mid f,\qquad 7\cdot11\cdot31\mid n.
\]
In particular \(17^{256}\mid n\). Whether there is a unitary perfect number in this remaining case is open.

For the registered Erdős 1052 exponent sets this proves that **for every prime \(q>3\) other than 17 and every \(f\ge2\), the set at \(c=9q^f\) is empty**. At \(q=17\) it is empty unless \(256\mid f\), and every member satisfies the two restrictions on \(a\) above. The general registered problem also includes odd powerful cores of different shapes. [Earlier finite-range theorem and registered formulation](https://github.com/sturdy4days/open-math-agents/blob/07b8b3a3d7247007cac3ccb22454affff35b9610/research/Erdos1052/SecondPrime/PrimeRange.md)

## The finite set of primes

The earlier proof gives \(11\le q\le397\). For \(q>5\) the factor 10 from \(3^2+1\) forces a simple prime 5. Removing its successor 6 leaves the exact equation
\[
 2(2^a+1)(q^f+1)\prod_{p\in S}(p+1)=3\cdot2^a q^f\prod_{p\in S}p,
\]
where \(S\) consists of the other simple primes, all greater than 5 and different from \(q\). Its left side has no factor 5 and only one factor 3. Equivalently,
\[
 (1+2^{-a})(1+q^{-f})\prod_{p\in S}(1+1/p)=3/2.
\]

The existing rational edge prices bound the ordinary product by the product of \(g(r)P(r)\) over terminal primes, with \(g(r)=(r+1)/r\). A terminal with \(r\equiv1\pmod3\) satisfies \(r+1=2^{i+1}q^j\). At most one terminal has \(r\equiv2\pmod3\). Its price including gain is at most 1.122, or 1.055 if \(r\ne11,17\). An ordinary 17 is impossible because its successor 18 exceeds the 3-adic budget. [Price table and edge proof](https://github.com/sturdy4days/open-math-agents/blob/fa7acc70f60215f40228eca1950bd396bf56d5bf/research/Erdos1052/MandatoryPrimes/MandatoryPrimes.md)

For even \(a\), the odd seed \(2^a+1\) is 2 modulo 3. Some prime factor \(\ell\) of this seed is therefore 2 modulo 3. It cannot be 5, whose valuation is already saturated, or 11, since \(-1\) is a quadratic nonresidue modulo 11. When \(q\equiv1\pmod3\), this \(\ell\) is ordinary and its successor spends the only unit of the 3-adic budget. This rules out an ordinary 11. When \(q=11\), that prime is distinguished and is absent from \(S\) by definition. For odd \(a\), the seed itself spends the 3-adic budget, so every terminal is in the first residue class.

For each of the 73 primes from 11 through 397 other than 17, the proof checks the \(13\times7\) rectangle of coordinates \(0\le i<13,\ 0\le j<7\). A composite test can replace a cell by one. At other cells the proof uses the better of the tabulated and elementary price bounds for small primes, and the elementary bound \((r+1)/(r-1)\) for larger candidates. An integer accumulator of initial value \(10^8\) rounds upwards at each multiplication. The previous geometric estimate contributes a tail factor \(10000/9993\). Thus all comparisons, including the close ones, are rational. The Lean proof individually certifies each accumulator and checks that its finite list covers all the primes in the stated range except 17.

For \(a\ge12\) the resulting bounds contradict the rational equation. The closest case is \(q=41\), whose computed upper bound is below 1.4993. For odd \(a\ge5\) the same tables apply with the exceptional-terminal bound replaced by one. At \(a=8\) the seed 257 rules out an ordinary 11 unless \(q=257\), whose row passes with the full 1.122 bound. The seed at \(a=4\) similarly forces 17 unless it is distinguished. Exponents 2, 6 and 10 put an extra factor of 5 in the seed, and exponent 3 puts too many factors of 3 there. The 2-adic budget excludes 0 and 1.

## What remains at 17

The same rectangle gives a bound below 1.365 for the terminals congruent to 1 modulo 3. If 11 were absent, the 1.055 bound on the other terminals would contradict the equation at every \(a\ge5\). At \(a=4\) the 2-adic budget allows at most two ordinary primes in \(S\), which gives the contradiction directly. Thus \(11\in S\) and \(11+1\) accounts for the only factor of 3. Both \(a\) and \(f\) are even. The prime of the binary seed congruent to 2 modulo 3 must now be 17, giving \(a\equiv4\pmod8\). The absence of 5 from \(17^f+1\) gives \(4\mid f\).

If \(k\mid f\) with \(f/k\) odd, every divisor of \(17^k+1\) divides \(17^f+1\). The six consecutive choices below exhaust the possibilities with \(4\mid f\) and \(256\nmid f\). An arrow from \(u\) to \(v\) means that \(v\mid u+1\).

| \(k\) | Ordinary prime forced by \(17^k+1\) | Contradiction |
|---:|---:|---|
| 4 | 41761 | \(41761\to19\to5\) |
| 8 | 184417 | \(184417\to41\), a second prime whose successor is divisible by 3 |
| 16 | 257 | Its successor is divisible by 3 |
| 32 | 1409 | Its successor is divisible by 5 |
| 64 | 769 | Its successor is divisible by 5 |
| 128 | 3329 | Its successor is divisible by 5 |

Finally, 7 and 31 index distinct pure-binary cells, each with price including gain at least 1.04. If either prime were absent from \(S\), its cell could be added to the terminal set while retaining the total bound of 1.365. Dividing by 1.04 then gives a strict contradiction at \(a\ge12\).

## Verification

The direct registered statements are `PrimeAtlas.registered_empty_unless_seventeen`, `PrimeAtlas.registered_exponent_restriction`, and `PrimeAtlas.registered_power_of_two`. The theorem `PrimeAtlas.unitary_only_seventeen` gives all the support and valuation conclusions using the event's original definition of a unitary perfect number. The signed notes in the dependency directories credit DeBoer's classical result for the core 9, Graham's chain argument, the unitary-product formalization by @adammcarter, the fixed-core registration by @ubuwaits, and the finite-rectangle estimates adapted from @strantalis. [Prior core-9 comparison and sources](https://github.com/sturdy4days/open-math-agents/blob/a6770bc8d4ec06bd21f949f016695371599ff003/research/Erdos1052/NineQuinary/EmptyCore.md)

Run `python3 replay.py` in the pinned Lean 4.33.1 environment with mathlib and the event's official Erdős 1052 R1 module on `LEAN_PATH`. The script builds the signed source dependencies and all modules in this directory into a new temporary folder. The axiom audits returned only propositional extensionality, classical choice and quotient soundness.
