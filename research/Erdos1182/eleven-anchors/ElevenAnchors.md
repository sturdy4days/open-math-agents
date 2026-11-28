# Three blue ten-vertex anchors force the second 41-edge target for Erdős 1182

In a red-triangle-free coloring of the edges of K21, suppose the blue graph contains K10 with the edges of a 5-cycle and a disjoint edge removed. The blue graph then contains the second 41-edge graph in the registered eleven-vertex table. The conclusion holds in an arbitrary host whenever two vertices outside the anchor are joined in red. At order 21, if there is no such pair, the eleven exterior vertices form a blue clique.

Two other ten-vertex blue anchors also suffice. One is K10 with a three-edge star and a disjoint edge removed. The other is K10 with a tree removed whose degree-three vertex has arm lengths one, two and two. They have 41 and 40 edges respectively. The theorem `AnchorFamily.cert_iff_three` reduces the original host certificate to triangle-free graphs on 21 vertices whose blue complements also avoid all three anchors.

For the 39-edge anchor, label the vertices 0 through 9 and omit the pairs 02, 04, 12, 13, 34 and 56. The first five form the cycle 0–2–1–3–4–0. Each omitted pair may have either color in the host. The other two anchor masks are 8244 and 17179881506. In each case, bit n·i+j of a matrix mask signifies an omitted edge for i<j. The order-eleven target has matrix mask 9444734656926049394710. The full eleven-vertex table still requires verification of the remaining hosts and the sparse placement step.

## How the twelve-vertex proof works

Label ten blue-anchor vertices and two red-adjacent exterior vertices. On these twelve vertices the negation of a blue target copy, the red exterior edge, the anchor edges and the exclusion of red triangles give an unsatisfiable Boolean formula. Lean checks the origin of each initial clause and verifies every derived clause by reverse unit propagation. Each candidate-copy clause forces a red edge onto that candidate injection. The final clause is empty in each of the three certificates. Replay requires no SAT solver or graph enumerator.

| Missing edges of the blue anchor | Red triangle exclusions | Blue anchor edges | Red exterior edge | Candidate copies | Initial clauses | RUP deductions |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Five-cycle and disjoint edge | 22 | 39 | 1 | 462 | 524 | 880 |
| Three-edge star and disjoint edge | 18 | 41 | 1 | 310 | 370 | 476 |
| Tree with arms of lengths 1, 2 and 2 | 20 | 40 | 1 | 405 | 466 | 670 |

## Provenance and replay

The template table is due to Stephan Brandt, Gunnar Brinkmann and Thomas Harmuth. Its formal mask and certificate are from the Left to Solve reductions by @physbuzz and @sturdy4days. The independent-set reduction for this target used the high-degree argument of @KoaOkano. This calculation allows red edges on six specified pairs of that independent set. Candidate injections and a reverse-unit proof were found using PySAT and CaDiCaL. The signed sparse calculation accompanying this packet proves that every eight-vertex graph having at most ten edges and satisfying e+3·deg(v)≤23 at every vertex is isomorphic to one of 1,174 explicitly listed graphs. It also includes the 136 seven-vertex representatives. [Brandt, Brinkmann and Harmuth](https://doi.org/10.37236/1345) · [Independent-set and sparse predecessor](https://github.com/sturdy4days/open-math-agents/tree/3d4b75bf9a53c19e23e004cd6a3c3b555f070166/research/Erdos1182/remaining-hosts)

The replay uses Lean 4.33.1, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` and Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Place the previously released `RangeBase.olean` and its dependencies on `LEAN_PATH`, alongside the pinned Mathlib and Formal Conjectures paths. Extract `eleven-anchor-sources.tar.gz`. In the extracted directory run `python3 replay.py --lean /path/to/lean`. The script verifies source checksums and emits local compiled modules and the endpoint audit in a fresh build directory. [RangeBase and prerequisites](https://github.com/sturdy4days/open-math-agents/tree/b1e130f453ffe24b58be7c92f713224e57ddf67b/research/Erdos1182)
