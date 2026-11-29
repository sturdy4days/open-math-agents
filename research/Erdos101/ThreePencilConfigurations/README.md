# Three pencils of four-point lines

Let S be a finite real planar point set with no five collinear. Fix three noncollinear points of S as centers. Let W consist of marked points off the sides of their triangle such that the line from each center to each marked point contains exactly four points of S. There is a subset U of W with $31|U|\ge |W|$ such that each retained point has six private companions. Each focal line supplies two of them. The resulting seven-point sets are pairwise disjoint, including their points outside W, and each of the three maps sending a marked point to its focal line is injective on U. [Planar theorem](src/RegisteredPatches.lean)

Remove the centers and partition the remaining points by their lines through each center. Each part has size at most three. A closed neighborhood in the resulting graph consists of a marked point and the three parts containing it. A walk of two steps reaches at most 31 points. It starts with at most six neighbors, and from each it suffices to move into one of the other two partitions, giving at most four more points. Choosing a maximal family of disjoint neighborhoods covers W by the corresponding radius-two balls. [Finite packing proof](src/PencilPacking.lean) · [Geometry of the seven-point sets](src/PlanarPatches.lean)

## The role of the local degree hypothesis

Erdős 101 branch #41675 H2 also requires linearly many four-rich lines through **each** marked point. The packing preserves that requirement on U and changes its density parameter from η to η/31. Uniform bounded-degree capture under that hypothesis remains open. [Registered problem](https://github.com/lefttosolve2/open-math-agents/pull/41675)

Dropping the local degree condition permits arrangements where the three prescribed pencils are the only four-point lines. For fixed d and marked points on $(t,t^{d+1})$, any nonzero real bivariate polynomial of total degree at most d vanishes on at most $d(d+1)$ of the marked points. Lean checks this bound for every finite parameter set. For positive parameters, Descartes’ rule of signs gives the sharper strict bound $\binom{d+2}{2}$ on the number of zeros. The accompanying construction chooses integer coordinates and avoids finitely many unintended incidences as each companion is added. Its general incidence argument is given in the construction note. The packet includes a separate Lean certificate for a 52-point instance and a Python program to construct and verify other sizes. [Polynomial proof](src/SparsePowerCurve.lean) · [Positive-parameter bound](src/PositiveCurve.lean) · [Construction and scope](examples/Construction.md) · [Finite incidence certificate](src/SparsePencilSample.lean)

In the 52-point sample, seven points lie on $y=x^3$. There are 21 four-point lines, three through each marked point, and 1,200 ordinary lines. For η=1/8, the required number of lines through each marked point is at least seven. The example isolates the missing hypothesis. [Sample coordinates](examples/sample.json) · [Census](examples/sample-verified.json)

## Extending prescribed centers

If all marked points have many four-rich neighbors, a separate averaging argument adds a center to a prescribed set B in general position. It bounds the excluded old secants by $2\binom{|B|}{2}$ points outside B, and removes at most $2|B|$ further witnesses on secants through the new center. The surviving witnesses are common rich-line neighbors of all the centers in the enlarged set. [One-center theorem](src/AnchoredStep.lean) · [Secant counts](src/PairLineBlocking.lean)

For any fixed number t of added centers, this can be iterated. If $|S|\le e|W|$ and every marked point has at least $|S|/d$ rich neighbors, all sufficiently large configurations admit an extension retaining at least $|S|/[e(4d)^t]$ common witnesses. The extended centers remain in general position and the retained witnesses avoid their pairwise secants. [Iterated extension](src/AnchoredIteration.lean)

With the three original centers and the registered local degree hypothesis, this gives $3+t$ centers for every fixed $t$. They contain the original centers, no three of them are collinear, and a positive-density subset of the original marked points lies on a four-rich line with **every** new center. Those points avoid all center-to-center lines. Writing $d=\lceil1/\eta\rceil$, the proof supplies density at least $1/[d(4d)^t]$ once $S$ is sufficiently large in terms of $\eta,t$. [Three-center specialization](src/ThreeAnchors.lean)

## Replay

Use Lean 4.33.1 with the pinned mathlib and Formal Conjectures revisions in the source record. From the pinned Formal Conjectures checkout run `lake exe cache get` and `lake build FormalConjecturesUtil`. From the packet directory run

~~~sh
sha256sum -c SHA256SUMS
python3 examples/check_lean_rows.py
python3 replay.py --project /path/to/formal-conjectures --report my-replay.json
~~~

The runner checks the compiler and library revisions, regenerates the example coordinates, compares its complete incidence census, and compiles the source files in an empty directory. It checks the axiom reports for all public endpoints. For relocated compiled libraries use `--mathlib-lib` and `--formal-lib`. [Replay record](verified.json) · [Sources and credits](Sources.md)
