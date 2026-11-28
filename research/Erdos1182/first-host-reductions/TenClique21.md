# A blue ten-clique forces the first 41-edge target on twenty-one vertices

Let H be the first order-eleven template in the registered Erdős 1182 small-values table. Its row-major missing-edge code is 158495020111019088292975255562. If a red triangle-free graph on 21 vertices contains an independent ten-set, then its blue complement contains H. Consequently every candidate obstruction has independence number at most nine and maximum red degree at most nine.

## Proof

Let S be the independent ten-set. If a vertex outside S sends at most four red edges to S, place vertex 1 of H at that vertex and its six neighbors at six blue neighbors in S. The other four target vertices fill the four remaining positions of S. Hence, assuming avoidance, every exterior vertex sends at least five red edges into S.

First suppose that the eleven exterior vertices contain a red path y–x–z. The red neighbors of x in S are disjoint from the red neighbors of y in S by triangle-freeness. Both sets have size at least five and are subsets of the same ten-set. Each has exactly five elements. Write A for the five red neighbors of x in S. All five are blue neighbors of both y and z, and the edge yz is also blue. Send target vertices 1 and 3 to y and z. Send the four target vertices 0, 2, 4, 7 to any four vertices of S outside A, and send the five remaining target vertices to A. The eight cross pairs from {1,3} to {0,2,4,7} are all missing from H. This gives a blue copy.

If the exterior contains no red path with two edges, each of its eleven vertices has at most one exterior red neighbor. Label them so every red edge joins a consecutive pair 0–1, 2–3, 4–5, 6–7 or 8–9. These five pairs are missing from H, which therefore embeds entirely in the blue exterior. The labeling lemma works for every matching with isolates on 2k+1 vertices.

Finally, the red neighborhood of each vertex is independent. Independence number at most nine therefore gives maximum red degree at most nine.

## An induced twelve-vertex star forest suffices

Every set of twelve vertices in an avoiding graph must contain a red path on four distinct vertices. Indeed, a triangle-free graph without such a path is a star forest. In a component with a path of length two, any further vertex must adjoin its middle vertex, since adjoining an endpoint extends the path and adjoining both endpoints creates a triangle or a four-vertex path.

A star forest on twelve vertices with at most two nontrivial components has ten independent vertices after deleting its nontrivial centers. With at least three nontrivial components, delete a center of a largest star. The other eleven vertices have red stars whose sorted numbers of leaves fit one of six profiles: (1,1,1,1,1), (2,1,1,1), (3,1,1), (2,2,2), (4,1), or (3,3). Each profile occurs among the missing edges of H. For instance, two disjoint three-leaf stars have centers 1 and 7 and leaf sets {0,2,4} and {3,6,8}. The other five witnesses are given in `verify_star_forests.py`.

The Lean endpoint `FirstBipartite.Star.forces` accepts any positive nondecreasing sequence of component sizes summing to twelve, together with the induced star-forest labeling. It checks an explicit blue embedding or an independent-ten-set witness for every such sequence. The separate Python checker verifies the six profiles and splits all 77 forest types into 37 ten-set cases and 40 direct embedding cases.

## One further induced root

A separate finite proof excludes the induced ten-vertex red root with triangular edge code 140868 in a maximal red triangle-free graph on 21 vertices. The proof uses the 41-edge matrix above. It has 4,168 distinct input clauses, 4,354 deductions and 107,790 unit hints. The Lean kernel checks the clause origin and every deduction. The theorem `FirstRoot48.registered` concludes that the original registered target embeds in blue from the root assumption. The earlier portable Python certificate covers this root and three others. [Earlier four-root certificate](https://github.com/sturdy4days/open-math-agents/blob/10ada99c29c74eb12d9a68d071ecbd1cccab72a6/research/Erdos1182/first-bipartite/RootCertificates.md)

## Reproduction

Use Lean and Mathlib v4.33.1. For the independent-ten-set theorem, place the compiled `BipartiteLower` and Mathlib dependencies on `LEAN_PATH`, then run `python3 replay_ten_clique.py`. Add `--registered` when the original `RegisteredFirst` and `RangeBase` modules are on that path. [First signed source packet](https://github.com/sturdy4days/open-math-agents/blob/10ada99c29c74eb12d9a68d071ecbd1cccab72a6/research/Erdos1182/first-bipartite/Bipartite.md)

For the independent root certificate, extract `FirstRoot48Lean.tar.gz` and run `python3 replay_first_root.py --prior-path "$LEAN_PATH"` in the extracted directory. The archive includes the RUP checker and the general indexed graph-clause rules. The graph adapter also uses the published `Records`, `SortedHosts`, and `RangeBase` modules and their dependencies. [Shared Ramsey source packet](https://github.com/sturdy4days/open-math-agents/tree/6c05e542bfe616c375fd70d8dd544c2b8bd6a40f/research/Erdos1182)
