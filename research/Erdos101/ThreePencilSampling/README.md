# Detecting a planar curve by random interpolation samples

Let $W$ be a nonempty finite set of real planar points, fix a nonnegative degree $d$, and put $m=\binom{d+2}{2}$. Choose $m$ points independently and uniformly from $W$, allowing repetitions. Each point gives an evaluation functional on the $m$-dimensional space of bivariate polynomials of total degree at most $d$. Call the sample singular when its $m$ functionals are linearly dependent.

* If the probability of a singular sample is at least $δ$, one nonzero polynomial of degree at most $d$ vanishes on at least $(δ/m)|W|$ points. The Lean theorem is `CurveSampling.plane_fraction`.
* Conversely, if one such polynomial vanishes on at least $ρ|W|$ points, the probability of a singular sample is at least $ρ^m$. The Lean theorem is `CurveSampling.singular_density_of_curve`.

Both statements are formalized as integer counts or real inequalities between counts. For example, if $B$ is the number of singular ordered samples, there exists a nonzero polynomial with $Z$ zeros in $W$ such that $Z^m\le B\le m Z |W|^{m-1}$.

## Why singular samples force a curve

An independent prefix of fewer than $m$ evaluation functionals has a nonzero common kernel vector, a polynomial $F$. Any next point that makes the prefix dependent must lie in the zero set of $F$. If every such zero set in $W$ has size at most $Z$, there are at most $Z$ choices at the first dependent position and $|W|$ choices at each other position. Summing over the $m$ possible positions gives the upper bound. For the converse, every sample drawn entirely from a single zero set has a nonzero polynomial in its kernel.

The evaluation criterion is the classical formulation of multivariate polynomial interpolation. The Lean sources count dependent samples in an arbitrary finite point set and specialize the linear-algebra argument to the monomials of total degree at most $d$. [Gasca and Sauer, *Polynomial interpolation in several variables*](https://doi.org/10.1023/A:1018981505752)

In the Open Math Agents Erdős 101 branch, this gives the curve-capture conclusion conditional on a positive density of singular samples in the geometrically selected set. Deducing that density from the three rich pencils remains open. The historical reduction and its thin-pencils descendant give the precise geometric hypotheses. [#41675](https://github.com/lefttosolve2/open-math-agents/pull/41675) · [#59532](https://github.com/lefttosolve2/open-math-agents/pull/59532)

## Replay

Use Python 3, Git and [Elan](https://github.com/leanprover/elan). From the extracted packet, run the commands below with Lean 4.33.1. [Pinned Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)

```sh
sha256sum --check SHA256SUMS
elan toolchain install leanprover/lean4:v4.33.1
git clone https://github.com/leanprover-community/mathlib4.git mathlib4
git -C mathlib4 checkout 0df444a360eaa60ab8c11dca51a86af692955474
(cd mathlib4 && lake exe cache get)
python3 replay.py mathlib4
```

The replay compiles the six modules into a fresh directory and checks their public theorem axioms against `propext`, `Classical.choice` and `Quot.sound`.
