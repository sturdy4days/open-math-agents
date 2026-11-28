# Uniform prefix profiles at logarithmically almost every integer length

Let \(R(N)=r_3(N)\). Call \(N\) exceptional at tolerance \(0<\varepsilon\le1\) if either of the following inequalities fails for any integer \(0\le n\le N\) and any extremal three-term-progression-free set \(A\subseteq[0,N)\):

\[
  \left|\frac{R(n)}{R(N)}-\frac nN\right|\le\varepsilon,
  \qquad
  \left|\frac{|A\cap[0,n)|}{R(N)}-\frac nN\right|\le\varepsilon.
\]

The exceptional lengths have logarithmic density zero. More quantitatively,

\[
  \sum_{\substack{1\le N<X\\N\text{ exceptional}}}\frac1N
      =O_\varepsilon(\sqrt{\log X}).
\]

The quantifiers are simultaneous over every prefix and every maximizer. For example, the same conclusion bounds the discrepancy on every subinterval by \(2\varepsilon\), by subtracting two prefix counts. The sum ranges over all positive integer lengths.

## From dyadic endpoints to arbitrary lengths

Consider \(Q/2\le M\le Q\) and put \(\delta=\varepsilon/8\). Suppose \(R(k)/R(Q)\) is within \(\delta\) of \(k/Q\) for every \(k\le Q\). For \(0\le n\le M\), let \(x=R(n)\), or let \(x\) count the elements below \(n\) in any maximizing subset of \([0,M)\). In both cases

\[
  R(M)-R(M-n)\le x\le R(n).
\]

Consequently \(x/R(Q)\) lies between \(n/Q-2\delta\) and \(n/Q+\delta\), while \(R(M)/R(Q)\) is at least \(1/2-\delta\). Writing \(t=n/M\), the difference between \(x/R(Q)\) and \(tR(M)/R(Q)\) is at most \(3\delta\). Division by \(R(M)/R(Q)\) gives a discrepancy of at most \(3\delta/(1/2-\delta)\le\varepsilon\). Thus any bad length in \([2^j,2^{j+1})\) forces a bad endpoint \(2^{j+1}\) at tolerance \(\varepsilon/8\).

Each such dyadic interval has total harmonic weight at most one. The signed geometric-scale theorem bounds the number of exceptional endpoints among the first \(m+1\) by \(h+128h\sqrt{(m+1+h)\log 2}/\varepsilon\) for any \(h\) with \(2^{-h}\le\varepsilon/32\). Taking \(m=1+\lfloor\log_2 X\rfloor\) yields the stated bound. Dividing by \(\log X\) gives zero in the limit. [Geometric-scale theorem](https://github.com/sturdy4days/open-math-agents/blob/72a392c3335978467df877866cb11f82674adba6/research/Erdos142/TypicalScales.md)

## Verification

`HarmonicProfiles.lean` imports the adjacent signed `TypicalScales` module. Build `FormalConjectures.ErdosProblems.142` in the pinned Formal Conjectures checkout `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Lean 4.33.1. In the directory containing both sources, add that directory to the project’s `LEAN_PATH`, run `lean -o TypicalScales.olean TypicalScales.lean`, then run `lean HarmonicProfiles.lean`. The three final axiom checks cover the transfer across the upper half of an interval, the dyadic finite harmonic bound, and logarithmic density zero on all integers. The fixed-length asymptotic equivalent in Erdős problem 142 remains open.
