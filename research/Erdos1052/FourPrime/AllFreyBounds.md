# Necessary size and factorization of a unitary perfect number coprime to 3

A unitary perfect number \(n\) with \(3\nmid n\) satisfies all three inequalities

\[
  2^{1480}\mid n,\qquad \#\{p\text{ odd prime}:p\mid n\}\ge1040,\qquad n>10^{4353}.
\]

For the registered branch with \(v_2(n)\equiv4\pmod8\), the exponent is at least 1484. Frey’s 1978 paper gives 144 for the exponent and the odd prime count, and \(10^{440}\) for the size. No example coprime to 3 is known. The branch’s requested uniform upper bound on the exponent remains open. [Frey, pp. 95–96](https://www.e-periodica.ch/view/edm-001/1978/33/105) · [Exponent proof](FourPrime.md) · [Combined Lean theorem](AllFreyBounds.lean)

## Counting distinct odd primes

Write \(r\) for the number of odd prime divisors of \(n\). The exponent proof prices a component \(p^e\) according to \(v_2(1+p^e)\). To count the components, assign each the same factor \(b=20001/20000\). Their total is \(b^r\). Retain the four constraints on simple prime factors whose successor is divisible by a marked member of \(\{5,7,13,19\}\), with price \(91/90\) per occurrence. The sixteen cases use the same verified trial-division table as the exponent proof.

If \(r\le1039\), the already established exponent bound gives \(1+2^{-v_2(n)}<1000001/1000000\). Multiplying this rational ceiling by \(b^{1039}\) gives at most \(10533228/10000000\). In the least restrictive of the sixteen verified cases, the remaining product still gives a total below 1.999967. Unitary perfection makes the total exactly 2, so \(r\ge1040\). [Component bound](OddCount.lean) · [Independent arithmetic check](check_rank.py)

## Bounding the odd part

An odd prime \(p\mid n\) contributes at least \(p\) when \(p\equiv1\pmod3\), and at least \(p^2\) otherwise. There are exactly 1040 eligible primes whose minimum contribution is less than 17978. Every larger contribution is at least 17978. Replacing a missing prime from this set by an extra prime outside the set can only increase the product. The Lean kernel checks that the product of these 1040 minimum contributions, multiplied by \(2^{1480}\), is greater than \(10^{4353}\). [Size proof](WeightedSize.lean)

For replay, follow the [exponent proof instructions](FourPrime.md), then compile `RankPrices`, `RankScalar`, `OddCount`, `WeightedSize`, the sixteen `RankCut` modules and `AllFreyBounds`. Its audit covers the rank certificate, the minimum-product comparison and all three bounds.
