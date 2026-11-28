# A two-adic bound for unitary perfect numbers coprime to 3

If a positive unitary perfect number \(n\) is coprime to 3, then \(2^{242}\mid n\). If its exponent \(a=v_2(n)\) satisfies \(a\equiv4\pmod8\), then \(a\ge244\). No such number is known. The uniform upper bound on \(a\) requested by the registered Erdős 1052 branch remains open.

H. A. M. Frey proved in 1978 that \(a\ge144\), that \(n\) has at least 144 distinct odd prime divisors, and that \(n>10^{440}\). The result here improves the first of those three inequalities. The unitary product identity is due to M. V. Subbarao and L. J. Warren. The Lean file imports Adam Carter’s public proof of that identity and adapts his proofs of evenness and of the unitary abundancy identity. [Frey, original paper, pp. 95–96](https://www.e-periodica.ch/view/edm-001/1978/33/105) · [Registered reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.lean)

Write \(q^e\parallel n\) for an odd prime power. It contributes \(w=1+q^{-e}\) to the abundancy product. Its cost is \(c=v_2(1+q^e)\). Multiplicativity gives the exact relations

\[
  2=(1+2^{-a})\prod w,\qquad \sum c=a+1.
\]

Take \(b=3001/3000\). For \(q<3000\) the program bounds \(w/b^c\) by the largest of 1, \((1+q^{-2})/b\), and, when \(q\equiv1\pmod3\), \((1+q^{-1})/b^{\min(7,v_2(q+1))}\). The second choice covers every repeated prime. The third covers every simple prime, since \(3\mid q+1\) would force \(3\mid 2n\). For \(q\ge3000\) the quotient is at most 1. Thirty blocks of one hundred integers give an upper bound of \(1844994/1000000\) for the product of the finite factors. All rounding is upwards and every comparison is checked over the rationals.

Every odd component has \(w\le8/7\). Combining this with the cost identity first gives \(a\ge4\). The finite bound then rules out \(4\le a<20\) and \(20\le a\le241\). The final two endpoints, the product certificate and both component inequalities pass the Lean 4.33.1 kernel using only `propext`, `Classical.choice` and `Quot.sound`. [Lean source](TwoAdic242.lean)
