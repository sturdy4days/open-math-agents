# A 35-edge triangle-good graph of order eleven and reductions for the larger Ramsey tables

A connected graph G on eleven vertices with 35 edges has R(K₃,G)=21. Consequently f(11)≥35. Together with the triangle-attachment theorem, this gives f(n)≥⌈3n/2⌉+18 for every n≥10. It improves the earlier lower bound by one at every odd n≥11. These are bounds on the original supremum over connected triangle-good graphs. The registered order-eleven value is 41.

The graph G is specified by the missing-edge mask 38695070982591807718973782. For labels i<j on eleven vertices, bit 11i+j marks a missing edge. The degrees in label order are 5, 6, 5, 5, 4, 8, 5, 6, 7, 10, and 9.

## Why 35 edges suffice

Every red-triangle-free graph on 21 vertices has a blue copy of the signed 33-edge ten-vertex graph, whose sharp Ramsey order is 19. Outside these ten vertices either there is a red edge, or the other eleven vertices form a blue clique. In the first case a certificate on the twelve selected vertices forces a blue G. Lean verifies all 340 initial clauses, their graph interpretation and 493 reverse-unit-propagation deductions. In the second case the clique contains G. The standard bipartite lower-bound coloring gives the matching lower Ramsey bound for a connected graph of order eleven. [Exact order-ten predecessor](https://github.com/sturdy4days/open-math-agents/blob/f37cc90ff29ad0c47f3fba8af3cb06608b8173a8/research/Erdos1182/order-ten/ExactOrderTen.md) · [Triangle-attachment proof](https://github.com/sturdy4days/open-math-agents/tree/b5312f8b4c799787a2ed895a617f632fbe86208f/research/Erdos1182/triangle-attachments)

## The eleven-vertex sparse placement

Lean verifies the full order-eleven sparse clause of the registered reduction. Every connected graph on eleven vertices with at most 23 edges embeds in at least one of the two specified eleven-vertex templates. Their matrix missing-edge masks are 158495020111019088292975255562 and 9444734656926049394710, in the order of the registered formula. The 225-module SparseAtlasEleven archive contains the complete proof. The remaining requirement for the corresponding F(11) lower bound is establishing the Ramsey host certificates for those templates. The order-twelve sparse calculation remains separate.

## The registered 41-edge target

The second 41-edge target has missing-edge mask 9444734656926049394710. The 33-edge blue ten-vertex graph again supplies an anchor. Its twelve omitted edges have 4,096 red-blue colorings. Of these, 896 contain a red triangle. For each of the other 3,200 colorings, Lean verifies an isomorphism onto one of 176 listed red graphs. Seventeen of these representatives imply one of the three earlier blue anchors. An eighteenth representative is a red 7-cycle with three isolated vertices on the ten selected vertices. A 107-clause, 98-deduction certificate and the eleven exterior vertices force the target in this case.

The original 41-edge certificate is therefore equivalent to checking the 158 explicit remaining induced red patterns in triangle-free hosts of order 21. The theorem also records the complete 176-pattern classification for every red-triangle-free host on at least 19 vertices. [Three-anchor predecessor](https://github.com/sturdy4days/open-math-agents/tree/c233006ab4d3a04f3688610c21816ded3aa3a94b/research/Erdos1182/eleven-anchors)

## A common argument for the four order-twelve targets

For any d≥1, suppose a triangle-free red graph on 4d+3 vertices contains K₂d₊₁ minus a single edge in blue. Then it contains in blue every (2d+2)-vertex target whose complement contains the tree formed from a d-edge star by extending one leaf by a further edge. At d=5 this tree embeds in the complement of each of the four registered twelve-vertex targets. It therefore suffices to check red-triangle-free graphs on 23 vertices whose blue complements also avoid K₁₁ minus one edge.

To see where the tree comes from, choose a red exterior edge if one exists. Its endpoints have disjoint sets of red contacts inside the anchor. When the single exceptional anchor edge is red, each endpoint meets at most one of its ends. Choose the exterior endpoint with at most d−1 contacts among the other 2d−1 anchor vertices. The red graph on this endpoint and the anchor fits inside the stated tree and isolated vertices. When the exceptional edge is blue, choose the exterior endpoint with at most d contacts among all 2d+1 anchor vertices. If there is no red exterior edge, the 2d+2 outside vertices form a blue clique.

## The primary ten-vertex template

The separate primary ten-vertex certificate studied in upstream PR #13543 reduces to 43 explicitly listed induced-root cases on maximal red-triangle-free hosts of order 19. The proof checks all 4,096 colorings of the secondary anchor, including 3,020 that already contain the primary in blue, and seven of the 50 remaining root types. One of the seven exclusions holds for maximal red-triangle-free graphs of arbitrary cardinality. The companion PrimaryTen.md and source archive give the exact hypotheses for the finite cases. [Upstream high-degree work](https://github.com/lefttosolve2/open-math-agents/pull/13543)

The underlying table is due to Stephan Brandt, Gunnar Brinkmann and Thomas Harmuth. The registered masks and associated Lean reductions are due to @physbuzz and @sturdy4days. @KoaOkano developed the earlier high-degree arguments. The numerical certificates in this supplement use kernel-verified reverse unit propagation and do not require a SAT solver to replay. [Brandt, Brinkmann and Harmuth](https://doi.org/10.37236/1345)

## Replay

Use Lean 4.33.1, Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474 and Formal Conjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53. Build the linked order-ten, triangle-attachment and eleven-anchor predecessors. Put their build directories and pinned dependencies on LEAN_PATH. Extract the main source archive and run `python3 replay.py --lean /path/to/lean` from its extracted directory. The primary ten-vertex packet has its own replay instructions and manifest.
