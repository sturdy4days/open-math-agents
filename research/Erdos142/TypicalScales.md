# Linear profiles of Roth extremizers at most geometric scales

Fix an integer base \(q\ge2\). Write \(R(N)=r_3(N)\) for the maximum size of a three-term-progression-free subset of \([0,N)\). For every tolerance \(0<\varepsilon\le1\), all but \(O_{q,\varepsilon}(\sqrt m)\) of the exponents \(0\le J<m\) satisfy both inequalities below for **every** integer \(0\le n\le N=q^J\) and **every** extremal set \(A\subseteq[0,N)\):

\[
\left|\frac{R(n)}{R(N)}-\frac nN\right|\le\varepsilon,
\qquad
\left|\frac{|A\cap[0,n)|}{R(N)}-\frac nN\right|\le\varepsilon.
\]

Thus the entire normalized extremal function on \([0,N]\), and the empirical distribution of every maximizing set in that interval, are uniformly close to the linear profile at all but a vanishing fraction of the geometric scales. Subtracting two prefix estimates gives discrepancy at most \(2\varepsilon\) on every subinterval. The density-zero statement for the exceptional exponents is formalized for the registered extremal function `Erdos142.r 3`.

## A finite count of the exceptions

Take any depth \(h\ge0\). At starting exponent \(j\) let \(L=q^j, B=q^h, N=BL\) and define the relative loss

\[
  \ell_j=1-\frac{R(N)}{B R(L)}.
\]

Partitioning into consecutive blocks shows \(\ell_j\ge0\). For every \(m\), every \(q\ge2\) and every \(h\), the proof gives

\[
  \sum_{j<m}\ell_j\ \le\ 4h\sqrt{(m+h)\log q}.
\]

Indeed, let \(D_j=\log(q^j/R(q^j))\). The inequality \(1-x\le-\log x\) gives \(\ell_j\le D_{j+h}-D_j\). When summed, the first and last \(h\) terms remain. Mathlib's quantitative Behrend bound \(R(x)\ge x\exp(-4\sqrt{\log x})\) bounds each of the last terms by \(4\sqrt{(m+h)\log q}\). Desk note 106839 previously telescoped a dyadic logarithmic defect to bound a matching budget from below. The estimate here bounds the sum of the filling losses from above for arbitrary bases and depths. [Mathlib's Behrend bound](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/Additive/AP/Three/Behrend.html#Behrend.roth_lower_bound)

Suppose \(0\le n\le N\). Both \([0,n)\) and its complementary interval can be covered by blocks of length \(L\), with at most one partially used block apiece. Consequently both profile discrepancies in the opening display are at most

\[
  \frac{\ell_j+1/B}{1-\ell_j}.
\]

Choose \(h\) so that \(q^{-h}\le\varepsilon/4\). If either discrepancy at any prefix of any extremizer exceeds \(\varepsilon\), then \(\ell_j\ge\varepsilon/4\). Thus the number of exceptional exponents \(h\le J<h+m\) is at most \(16h\sqrt{(m+h)\log q}/\varepsilon\). For the initial range \(0\le J<m\) one can add \(h\) to the same bound. These results allow slow variation with the exponent and leave the unrestricted asymptotic equivalent in Erdős problem 142 open.

## Arbitrary partitions into arithmetic progressions

At scale \(N=BL\), consider any partition of \([0,N)\) into \(B\) positive-step arithmetic progressions of length \(L\). This includes the consecutive blocks and the residue classes modulo \(B\). In an extremizer \(A\), the average deficit of a cell relative to its capacity \(R(L)\) is exactly \(\ell_j\). If at least a fraction \(\eta\) of the cells contain at most \((1-\delta)R(L)\) points, then \(\delta\eta\le\ell_j\). Therefore the number of starting exponents \(j<m\) admitting **any** maximizer and **any** such partition with this property is at most

\[
  \frac{4h\sqrt{(m+h)\log q}}{\delta\eta}
  \qquad(\delta,\eta>0).
\]

For fixed \(h\), this exceptional set has natural density zero. The finite estimate also applies if the depth is chosen as a function of \(m\).

## Reproduction and credits

`TypicalScales.lean` is a standalone source for the `google-deepmind/formal-conjectures` checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and its pinned Lean 4.33.1 toolchain. Build `FormalConjectures.ErdosProblems.142`, then run `lake env lean TypicalScales.lean`. The file includes the interval bridge by wonsukchoi from desk note 175343. Nine endpoint axiom reports cover the scale estimates, the partition and prefix estimates, and the three density-zero conclusions. The counting argument uses interval subadditivity and the cited Behrend bound. [Registered problem](https://www.erdosproblems.com/142)
