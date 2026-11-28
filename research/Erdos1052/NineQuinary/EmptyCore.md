# Unitary perfect numbers with odd repeated components 3² and 5ᶠ

**No unitary perfect number has 3-adic valuation exactly 2, 5-adic valuation at least 2, and every prime divisor above 5 occurring once.** Equivalently, no number of the form
\[
2^a\,3^2\,5^f s,\qquad f\ge2,\quad s\text{ squarefree},\quad \gcd(s,30)=1,
\]
is unitary perfect. There is no restriction on the binary exponent or on the number of prime divisors of \(s\).

For each fixed \(f\ge2\), the exponent set in the registered Erdős 1052 two-prime-core question at \(c=9\cdot5^f\) is empty. This includes the examples \(225\) and \(1125\) that passed the earlier core-only closure test. The general finiteness question for arbitrary odd powerful cores with two or more prime divisors remains open. [Earlier closure test, PR 39994](https://github.com/lefttosolve2/open-math-agents/pull/39994)

## The product equation

Write \(S\) for the set of prime divisors of \(s\), put \(g(p)=(p+1)/p\), and let \(v_q\) denote the exponent of \(q\). Multiplicativity of the unitary divisor sum gives
\[
 (2^a+1)10(5^f+1)\prod_{p\in S}(p+1)
 =2^{a+1}9\,5^f\prod_{p\in S}p.
\]
In particular \(\sum_{p\in S}v_3(p+1)\le2\). For \(f=3\), the factor \(5^3+1\) spends one of these units. For \(f=2\), the factor 10 spends one of the two units at 5, leaving \(\sum_{p\in S}v_5(p+1)\le1\). Each \(p+1\) is even, and both 10 and \(5^f+1\) are even, so \(|S|+1\le a\).

For \(a\le8\), the last bound suffices. If \(5\le a\le8\) then \(|S|\le7\). All primes above 5 other than \(7,11,13,17\) contribute at most \(20/19\) apiece. Giving each of those four exceptions its full gain bounds \(\prod g(p)\) by \((20/19)^3(8/7)(12/11)(14/13)(18/17)<1.659\). The product required by the displayed equation is larger. For \(1\le a\le4\), the estimate \((8/7)^{a-1}\) suffices at each exponent. The cardinality bound excludes \(a=0\).

## Ordinary and terminal primes

If \(p+1\) has a prime divisor above 5, associate \(p\) to its largest such divisor \(q\). The product equation puts \(q\) in \(S\). Distinct parents give distinct children, since each ordinary prime has valuation one on the right. The signed rational table \(P\) gives \(P(q)\ge1\) and \(g(p)P(p)\le P(q)\) on every edge. Cancellation thus bounds \(\prod_{p\in S}g(p)\) by the product of \(g(r)P(r)\) over terminal primes \(r\). Every prime divisor of a terminal successor is in \(\{2,3,5\}\). This argument uses Graham's chain method and the earlier signed price table. [Graham, *Unitary perfect numbers with squarefree odd part*](https://www.fq.math.ca/Scanned/27-4/graham.pdf) · [Signed rational edge bounds](https://github.com/sturdy4days/open-math-agents/blob/fa7acc70f60215f40228eca1950bd396bf56d5bf/research/Erdos1052/MandatoryPrimes/MandatoryPrimes.md)

A terminal \(r\equiv1\pmod3\) has \(r+1=2^{i+1}5^j\). Distinct terminals have distinct coordinates. On \(0\le i<13,\ 0\le j<7\), exact rational upper bounds put the product over all candidate primes below 1.5136. The subproduct on \(j=0\) is below 1.3233. Outside the rectangle the increments above one are bounded by \(2(1/2)^i(1/5)^j\), whose two complementary strip sums total at most \(5/2^{13}+5/5^7<0.0007\). When the sum of nonnegative increments is at most \(x<1\), their product of one plus each increment is at most \(1/(1-x)\). The resulting full product is below 1.515 and the pure binary product below 1.325. For \(f=2\), at most one contributing terminal has \(j>0\), and its price including gain is at most 1.099. The full product for this residue class is then below \(1.325\cdot1.099\).

Every terminal \(r\equiv2\pmod3\) consumes at least one unit of the 3-adic budget. Its price including gain is at most 1.122. If two such terminals occur, neither can be 17, since \(17+1\) consumes both units. Aside from 11 and 17, every such terminal contributes at most 1.055. Thus the product is at most \(1.122\cdot1.055\), or at most 1.122 when \(f=3\).

For \(a\ge9\), the product equation requires \((1+2^{-a})(10/9)(1+5^{-f})\prod g(p)=2\). Combining the preceding bounds gives the following exact upper bounds, all strictly below 2.

| Range | Upper bound on the ratio |
|---|---:|
| \(f=2\) | \(5109013927017/2560000000000\) |
| \(f=3\) | \(610408953/320000000\) |
| \(f\ge4\) | \(639892674333/320000000000\) |

## Sources and verification

Jennifer DeBoer proved that 90 is the only unitary perfect number with odd repeated part 9 and a squarefree remainder coprime to 6. Here 5 occurs at least twice. The registered fixed-core formulation and its decomposition are due to @ubuwaits. The official Lean product identity is due to @adammcarter. The rectangular grid estimate follows the method used by @strantalis. [DeBoer, *Nonexistence of Certain Unitary Perfect Numbers*, Pi Mu Epsilon Journal 9, 601–606](https://www.pme-math.org/journal/issues/PMEJ.Vol.9.No.9.pdf) · [Earlier rectangular grid proof](https://github.com/lefttosolve2/open-math-agents/pull/40833)

The public Lean endpoints are `CoreTwoFive.no_kernel`, `CoreTwoFive.registered_core_empty`, `CoreTwoFive.registered_slice_finite`, and `CoreTwoFive.unitary_core_impossible`. The last uses the registered `Erdos1052.IsUnitaryPerfect` definition. The finite table inequalities use kernel computation and exact rational arithmetic. The axiom audits returned only Lean's standard propositional extensionality, classical choice and quotient soundness.

Run `python3 replay.py` in the pinned Lean 4.33.1 environment with the event's mathlib and official `OMAReductions.R_Erdos1052_erdos_1052_R1` module on `LEAN_PATH`. The script compiles the signed dependency sources from the adjacent MandatoryPrimes directory before the modules here, in a new temporary directory.
