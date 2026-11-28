# A unitary perfect number coprime to 3 is divisible by \(2^{1480}\)

Let \(n\) be a unitary perfect number with \(3\nmid n\). Then \(v_2(n)\ge1480\). On the Erdős 1052 branch where \(v_2(n)\equiv4\pmod8\), this gives \(v_2(n)\ge1444\). H. A. M. Frey’s published lower bound for the same exponent is 144. No unitary perfect number coprime to 3 is known. The registered branch asks for a uniform upper bound on its possible exponents, which remains open. [Frey, pp. 95–96](https://www.e-periodica.ch/view/edm-001/1978/33/105) · [Registered branch](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2)

## The constraints on prime factors

Write \(a=v_2(n)\). For each odd prime power \(p^e\parallel n\), write \(w_p=1+p^{-e}\) and \(c_p=v_2(1+p^e)\). Unitary perfection gives

\[
  (1+2^{-a})\prod_p w_p=2,\qquad \sum_p c_p=a+1.
\]

For every odd prime \(\ell\), at most \(v_\ell(n)\) distinct odd primes \(p\) can satisfy both \(p\parallel n\) and \(\ell\mid p+1\). Each contributes a copy of \(\ell\) to the product of unitary divisor sums, which is \(2n\). Also every \(p\equiv2\pmod3\) has even exponent, since \(1+p^e\) would otherwise supply a factor of 3. These observations use the full unitary divisor identity of Subbarao and Warren. The implementation imports Adam Carter’s proof of that identity. [Registered product formula](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.lean)

Among \(5,7,13,19\), mark 5 if \(v_5(n)\le2\), and mark each other prime \(\ell\) if \(v_\ell(n)\le1\). For an odd prime \(p\parallel n\), let \(t_p\) count marked primes dividing \(p+1\). Put \(t_p=0\) for repeated components. If \(L\) is the marked set, then \(\sum t_p\le |L|+\mathbf1_{5\in L}\). An unmarked 5, if present, has exponent at least 4. Any other unmarked distinguished prime has exponent at least 2.

## The finite check

Set \(b=20001/20000\) and \(d=91/90\). For each fixed \(L\) the proof bounds \(w_p/(b^{c_p}d^{t_p})\) by the largest of the following three quantities.

* The value 1, which also covers absence of the prime.
* \((1+p^{-e_0})/b\), with \(e_0=4\) for the unmarked prime 5 and \(e_0=2\) otherwise.
* For an allowable simple prime, \((1+p^{-1})/(b^{\min(7,v_2(p+1))}d^{t_p})\). A simple prime must be 1 modulo 3, and a distinguished simple prime must be marked.

For \(p\ge20000\) the first quantity suffices. For smaller integers the kernel checks a trial-division table once. In each of the sixteen cases it then multiplies the finite factors using natural-number arithmetic. The accumulator begins at \(10^{12}\). Every multiplication by a fraction is rounded upwards, so after division by \(10^{12}\) the result bounds the true rational product. Two hundred blocks of one hundred integers cover the range \([0,20000)\).

The component identity first gives \(a\ge4\). For \(4\le a<1440\), the proof gives \((1+2^{-a})b^{a+1}\le43/40\), treating \(a<20\) and \(a\ge20\) separately. After including the maximum marked-prime contribution, all sixteen rational products are strictly smaller than 2. This contradicts unitary perfection. The largest upper estimate occurs when 7, 13 and 19 are marked and 5 is unmarked. Its upper estimate is below 1.99662.

With \(a\ge1440\) established, the same sixteen component products rule out \(a<1480\). In that range \((1+2^{-a})b^{a+1}\le107680585/10^8\); including this larger ceiling gives a maximum below 1.999974. The final source exports both exponent bounds and the divisibility theorem. [Final theorem](FourPrimeResult.lean) · [Independent integer calculation](check_1440.py)

## Replay

Use Lean 4.33.1 with the project's pinned Mathlib and build `FormalConjectures.ErdosProblems.«1052»` and `OMAReductions.R_Erdos1052_erdos_1052_R1` from the registered project. Add this directory to `LEAN_PATH`. Compile the sources in the following order with `lean -o Name.olean Name.lean`.

```
CostBudget   Envelope   Global   Donors   ThreeFree   FixedProduct
DonorEnvelope   RawPrices   SparseProduct   PrimeRows   FourPrimeBound   SharpenCore
FastCut0 through FastCut15   FourPrimeResult
```

The number in each `FastCut` filename encodes the marked primes. Bits 0, 1, 2 and 3 correspond to 5, 7, 13 and 19 respectively. The sixteen modules can be checked in any order. `FourPrimeResult.lean` reports the axioms of the finite certificate, the two bounds, the divisibility corollary and the supporting lemmas. The standalone Python cross-check uses the standard library and prints the final accumulator and the rounded upper bound for each case.
