# Unbounded errors in two proposed bounds for mixed van der Waerden increments

Write \(W(k,r)=w_2(k;r)=w(2,\dots,2,k;r)\). Conjecture 4.3 of Kaushik Maran, Sai Praneeth Reddy, Dravyansh Sharma and Amitabha Tripathi proposes, for \(r\ge k\ge3\), that both \(W(k+1,r)-W(k,r)\) and \(W(k+1,r+1)-W(k,r)\) are at most \(k\). The numerical table immediately preceding that conjecture already gives \(W(3,4)=8\), \(W(4,4)=12\) and \(W(4,5)=14\). At \((k,r)=(3,4)\) the two increments are 4 and 6. The following estimates quantify the failures for unbounded parameters. [Maran–Reddy–Sharma–Tripathi, *Some results on a class of mixed van der Waerden numbers*, Rocky Mountain J. Math. 48 (2018), Table 3 and Conjecture 4.3, p. 900](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf)

* For each prime \(p\ge11\), some \(3\le k<p\) has \(W(k+1,p)-W(k,p)\ge k+(p-3)/2\).
* For any integers \(K,M\ge1\), some prime \(p\) and some \(k\) with \(\max(3,K)\le k<p\) have \(W(k+1,p)-W(k,p)\ge(2-1/M)k\).
* Given \(a\ge3\) and any prime \(p>2a\), some \(a\le k<p\) has \(W(k+1,k+1)-W(k,k)\ge2k\). In particular these diagonal counterexamples occur for arbitrarily large \(k\).

There is also an explicit simultaneous family using the paper's published Theorems 2.1 and 2.3. For every prime \(p\ge5\), put \(k=p-1\) and \(r=p\). Theorem 2.3 gives \(W(k,p)<k(p-2)+2\), because equality requires prime \(k\), whereas \(p-1\) is even and at least four. Theorem 2.1 gives \(W(p,p)=p(p-1)+1\) and \(W(p,p+1)=p(p-1)+2\). On subtracting, the horizontal increment is at least \(2k\), and the diagonal increment at the same \((k,r)\) is at least \(2k+1\). This deduction uses those published results directly. The Lean theorems below give independent counting proofs of the three bulleted estimates, the exact prime diagonal, and the explicit bound \(W(k+1,k+1)-W(k,k)\ge2k\) whenever \(k+1\) is prime. [Theorems 2.1 and 2.3](https://doi.org/10.1216/RMJ-2018-48-3-885)

## Counting and summing the increments

A coloring avoids all the prescribed progressions exactly when the distinguished color is a \(k\)-AP-free set and each of the other \(r-1\) colors occurs at most once. Consequently the first unavoidable length is the least \(N\) with \(N-r_k(N)\ge r\), where \(r_k(N)\) is the largest size of a \(k\)-AP-free subset of \([1,N]\). The correspondence is included in the Lean proof.

Two bounds suffice. In \([1,kr]\) the \(r\) disjoint consecutive blocks of length \(k\) each require a hole, so \(W(k,r)\le kr\). For a prime \(p\), deleting the positive multiples of \(p\) from \([1,p(p-1)]\) leaves a \(p\)-AP-free set with only \(p-1\) holes. Indeed a possible common difference has size at most \(p-1\), and a progression of length \(p\) therefore meets every residue modulo \(p\). Thus \(W(p,p)\ge p(p-1)+1\). The exact value is already given by Maran et al. The Lean proof derives the lower bound from the interval extremal identity for \(N\le(k-1)\operatorname{minFac}(k)\). [Lean proof of the interval identity](https://github.com/sturdy4days/open-math-agents/blob/5a28d31d76ec78e8dbaa85dbf16406669dc2e9c7/research/Erdos142/Diagonal.lean)

A direct packing argument sharpens the upper bound to \(W(k,r)\le (r-1)k+1\) whenever \(r\ge k\). Pick a hole \(x=1+jk\) on the progression \(1,1+k,\ldots,1+(k-1)k\). After deleting \(x\), both of the remaining subintervals have length divisible by \(k\); together they contain \(r-1\) disjoint ordinary blocks, each requiring another hole. The diagonal bound \(W(k,k)\le(k-1)k+1\) follows, with equality at every prime. Subtract the bound at \(k\) from the equality at a prime \(k+1\) to obtain a diagonal increment of at least \(2k\).

For the first claim, suppose that the horizontal increment on the row \(r=p\) is at most \(k+(p-5)/2\) at every \(3\le k<p\). Sum and use \(W(3,p)\le3p\). This gives

\[
  2W(p,p)\le 6p+p(p-1)-6+(p-3)(p-5)=2p^2-3p+9.
\]

The prime lower bound gives \(2W(p,p)\ge2p^2-2p+2\), a contradiction for \(p>7\). The requested integer bound follows because \(p\) is odd.

For the second claim take \(a=\max(3,K)\) and a prime \(p\ge 2Ma+a+2\). If every horizontal increment from \(a\) to \(p\) were smaller than \((2-1/M)k\), summation from \(W(a,p)\le ap\) would give

\[
  2M W(p,p)\le 2Map +(2M-1)\bigl[p(p-1)-a(a-1)\bigr].
\]

The lower bound on the left exceeds the right by at least \(p(p-1-2Ma)+2M+(2M-1)a(a-1)>0\).

For the third claim, write \(F(k)=W(k,k)\). If \(F(k+1)-F(k)\le2k-1\) throughout \([a,p)\), then \(F(a)\le a^2\) and summation give \(F(p)\le p(p-1)+2a-p\), in conflict with the same prime lower bound. Arbitrarily large primes supply arbitrarily large \(a\).

## Reproduction and scope

`MixedIncrements.lean` imports the signed `research.Erdos142.Diagonal` module. Place both modules under their paths in a checkout of `google-deepmind/formal-conjectures` at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its pinned Lean 4.33.1 toolchain. Build `FormalConjectures.ErdosProblems.142`, compile `research/Erdos142/Diagonal.lean` to its adjacent `.olean`, and compile `research/Erdos142/MixedIncrements.lean` with the checkout root on `LEAN_PATH`. The `#print axioms` commands at the end cover the coloring equivalence, interval estimates, and increment theorems.

The two proposed lower bounds in Conjecture 4.3 and the fixed-length asymptotic in Erdős problem 142 remain separate questions. This research companion addresses the two proposed upper bounds.
