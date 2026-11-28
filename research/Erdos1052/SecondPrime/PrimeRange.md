# A finite range for the second repeated odd prime when the first component is 3²

Let \(n\) be unitary perfect with \(v_3(n)=2\). Suppose exactly one prime \(q>3\) occurs more than once in \(n\). Then
\[
\boxed{11\le q\le397.}
\]
The upper bound and the exclusion of 7 hold at every binary exponent and every \(f=v_q(n)\ge2\). The exclusion of 5 is the previously certified case. Consequently the exponent sets in the registered Erdős 1052 problem are empty for all cores \(c=9q^f\) with \(q=5\), \(q=7\), or \(q\ge401\) prime. This bounds the prime uniformly while the second exponent varies. The registered finiteness question remains open for other cores and for the remaining primes in this interval. [Earlier exclusion of 5](https://github.com/sturdy4days/open-math-agents/blob/a6770bc8d4ec06bd21f949f016695371599ff003/research/Erdos1052/NineQuinary/EmptyCore.md)

## Why 5 controls the remaining primes

Assume \(q>5\) and write \(a=v_2(n)\). The component \(3^2\) contributes 10 to the unitary divisor sum, so 5 divides \(n\). It occurs once because the second repeated odd prime is \(q\). After taking out its successor 6, let \(S\) be the remaining ordinary primes, all greater than 5 and different from \(q\). Cancelling the common factors gives
\[
2(2^a+1)(q^f+1)\prod_{p\in S}(p+1)
 =3\cdot2^a q^f\prod_{p\in S}p.
\]
This equation permits no factor of 5 on the left and at most one factor of 3. If \(a\) is odd, \(2^a+1\) uses that one factor. Its rational form is
\[
 (1+2^{-a})(1+q^{-f})\prod_{p\in S}(1+1/p)=3/2.
\]

Choose the largest ordinary prime dividing \(p+1\) other than \(q\), whenever one exists. The unitary equation forces the chosen prime into \(S\), and distinct parents have distinct children. Cancellation with the rational price function \(P\) from the earlier forest proof bounds the product of ordinary gains by the product of \(g(r)P(r)\) over terminals, where \(g(r)=(r+1)/r\). The choice of child excludes the distinguished prime \(q\), whose multiplicity need not be one. [Signed edge certificate](https://github.com/sturdy4days/open-math-agents/blob/fa7acc70f60215f40228eca1950bd396bf56d5bf/research/Erdos1052/MandatoryPrimes/MandatoryPrimes.md)

At most one terminal satisfies \(r\equiv2\pmod3\), and its price including gain is at most 1.122. Every other terminal has
\[
 r+1=2^{i+1}q^j,\qquad r\equiv1\pmod3.
\]
For \(j=0\) the product is below 1.325 by the earlier pure-binary certificate. For \(j\ge1\), use
\[
 g(r)P(r)\le\frac{r+1}{r-1}=\frac1{1-2/(r+1)}.
\]
Across all coordinates \(i\ge0,\ j\ge1\), the sum of \(2/(r+1)\) is \(2/(q-1)\). Finite products of \(1-x\) with nonnegative \(x\) of sum less than one are at least one minus that sum. Thus every finite mixed subproduct is at most \((1-2/(q-1))^{-1}\). For \(q\ge401\) it is at most \(400/398\). For \(q=7\) a separate \(13\times7\) rectangle, with 7 itself omitted, and two geometric strips give an upper bound of 1.19 on the entire good-terminal product.

For \(a\ge8\) the binary factor is at most \(257/256\). For odd \(a\ge3\) it is at most \(9/8\) and there are no terminals congruent to 2 modulo 3. In each case the two grid estimates make the left side of the rational equation strictly smaller than \(3/2\). For the other exponents, the 2-adic valuation gives \(a\ge2\). Exponents 2 and 6 put an extra factor of 5 into \(2^a+1\). At exponent 4 the prime 17 divides the seed and must be ordinary, since the distinguished \(q\) is either 7 or at least 401. Its successor 18 exceeds the total 3-adic budget.

## Verification and sources

The registered endpoints are `PrimeCore.registered_large_prime_empty`, `PrimeCore.registered_seven_empty`, and `PrimeCore.registered_prime_range`. The corresponding number-theoretic endpoint `PrimeCore.unitary_prime_range` uses the event's original `Erdos1052.IsUnitaryPerfect` definition. `PrimeCore.kernel_of_registered` and `PrimeCore.unitary_kernel` derive the same reduced equation from these two starting points. The finite grid, each geometric estimate and the two bridges were checked in Lean 4.33.1. Axiom audits list only propositional extensionality, classical choice and quotient soundness.

The product identity is from Subbarao and Warren, as formalized by @adammcarter. The fixed-core registration is due to @ubuwaits. This uses Graham's prime chains and the rectangular estimate introduced in the event by @strantalis. DeBoer's theorem covers the adjacent core 9 with squarefree remainder. [Subbarao and Warren](https://doi.org/10.4153/CMB-1966-018-4) · [Graham](https://www.fq.math.ca/Scanned/27-4/graham.pdf) · [DeBoer, pp. 601–606](https://www.pme-math.org/journal/issues/PMEJ.Vol.9.No.9.pdf) · [Previous grid estimate](https://github.com/lefttosolve2/open-math-agents/pull/40833)

Run `python3 replay.py` from a pinned event environment with mathlib and the official `OMAReductions.R_Erdos1052_erdos_1052_R1` on `LEAN_PATH`. The script builds the required signed sources from the adjacent MandatoryPrimes and NineQuinary directories and then this directory in a fresh temporary folder.
