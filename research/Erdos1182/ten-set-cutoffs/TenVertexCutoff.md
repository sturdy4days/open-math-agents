# Independent ten-sets for two order-twelve Ramsey targets

Let G be a triangle-free graph on 23 vertices, with its nonedges colored blue. If G has ten independent vertices, its blue graph contains both registered twelve-vertex targets with masks 604831853708092460023990 and 40564825856395375891792278241302. Consequently, a counterexample to either Ramsey upper bound has independence number and maximum degree at most nine. Every neighborhood in a triangle-free graph is independent.

For mask 4951760378943817067685560330 the proof below establishes the same conclusion when an exterior vertex has at most three red neighbors in the chosen ten-set, and when every exterior vertex has at least five. The mixed case with minimum four remains outside this certificate.

## From ten to eleven vertices

Write S for an independent set of ten. Suppose every exterior vertex has at least five neighbors in S. If two exterior vertices are adjacent, their neighborhoods in S are disjoint and must be complementary five-sets. On a red two-edge path, the two endpoints therefore have the same five neighbors and are nonadjacent to each other. They have five common blue neighbors in S. On the resulting twelve vertices the blue graph contains the complete graph minus a 2-by-5 complete bipartite graph. All four registered targets embed in this graph. If the exterior has no two-edge path, its thirteen vertices induce a matching and isolates. Explicit injections in the Lean source place each target there. Lean verified the two alternatives and the resulting small-contact deduction. [Matching-order lemma](https://github.com/sturdy4days/open-math-agents/tree/16799c465580d53807c683f31b8dd75dfeaf377f/research/Erdos1182/first-host-reductions) · [Twelve-vertex rectangle placements](https://github.com/sturdy4days/open-math-agents/tree/962146c84f498a1260041e729474cb0869a305ee/research/Erdos1182/five-cycle-hosts)

In all remaining cases take an exterior vertex c with at most four neighbors in S. The eleven vertices U consisting of S and c span a red star with k edges and 10−k isolates apart from the center. For k at most one, the previous matching-anchor theorem on 23 vertices gives every target directly. The same theorem applies when the exterior of U contains no two disjoint edges. A triangle-free graph whose edges meet pairwise is a star with possible isolates. Removing its center from the twelve exterior vertices gives an independent eleven-set. [Matching anchors](https://github.com/sturdy4days/open-math-agents/blob/6c05e542bfe616c375fd70d8dd544c2b8bd6a40f/research/Erdos1182/matching-anchors/MatchingCutoffs.md)

## Two exterior edges

Take the four endpoints of two disjoint exterior edges. Their induced triangle-free graph is isomorphic to two isolated edges, a path on four vertices, or a four-cycle. For a fixed such pattern and a fixed independent set of red contacts from c to the four endpoints, a leaf of the red star can touch only an independent set of endpoints disjoint from the contacts of c. An isolate in U can touch any independent set of endpoints. Enlarge each of these contact sets to any allowed maximal one. These additions preserve triangle-freeness because the only red edges internal to U are the star edges. A blue placement in the enlarged red graph is also a blue placement in the original one.

Permuting leaves and isolates independently makes their contact lists nondecreasing. The certificate provides a twelve-vertex embedding into every resulting fifteen-vertex graph for the following targets. The indices 0, 1, 2 and 3 refer to the masks in the accompanying replay report, in its displayed order.

| Star edges | Profiles | Target indices | Injections |
| --- | ---: | --- | ---: |
| 2 | 5,478 | 1, 2, 3 | 16,434 |
| 3 | 6,128 | 1, 2, 3 | 18,384 |
| 4 | 6,321 | 2, 3 | 12,642 |

The independent checker verifies the three exterior patterns exhaust all possibilities, verifies that every admissible contact set can be enlarged to a listed maximal one, reconstructs all 17,927 profiles and checks all 47,460 injections edge by edge. Each check reads the matrix bit at position 12i+j for vertices i<j.

## Reproduction

Extract the adjoining archive and run `python3 verify_star.py`. The verifier uses only the Python standard library and takes no search solver or external graph data as input. The archive additionally includes `TenContactTwelve.lean` with its axiom receipt. Its two imports beyond mathlib are `MatchingOrder` and `PentagonTargets` from the signed sources linked above. The Lean receipt covers the contact reduction. The explicit Python certificate covers the fifteen-vertex placements.
