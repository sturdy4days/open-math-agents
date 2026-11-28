# Sharp Erdős 1182 thresholds for hosts with a triangle-free homomorphic image on at most eleven vertices

Let C be a red graph admitting a homomorphism to any triangle-free graph on at most eleven vertices. If C has 21 vertices its blue complement contains both registered order-eleven targets. If C has 23 vertices its blue complement contains all four registered order-twelve targets. The thresholds are sharp in this host class. A red complete bipartite graph with two parts of size n−1 maps to a single edge. Its blue components have size n−1 and all six targets are connected.

| Target order | Missing-edge matrix masks |
| --- | --- |
| 11 | 158495020111019088292975255562, 9444734656926049394710 |
| 12 | 14855280693082744087392632874, 4951760378943817067685560330, 604831853708092460023990, 40564825856395375891792278241302 |

## A complete catalogue of triangle-free color graphs

A triangle-free color graph can be enlarged on the same vertices until it is maximal triangle-free. A homomorphism to the original graph remains a homomorphism to its enlargement. It therefore suffices to treat all maximal triangle-free graphs on at most eleven vertices.

In a maximal triangle-free graph every nonadjacent pair has a common neighbor. Remove a vertex v from such a graph H and write S for its neighborhood. Every remaining nonedge that has an endpoint outside S retains a common neighbor other than v. Consequently, in completing H−v to a maximal triangle-free graph P, every newly added edge has both endpoints in S. To recover H, remove all the edges of P internal to S and add a new vertex whose neighborhood is S.

Starting with the empty graph, the checker applies this construction to every subset S of every registered parent graph. It tests maximality of each result and validates an explicit vertex permutation for every surviving result. It independently checks that each registered graph is simple, triangle-free, maximal, reached by the construction and nonisomorphic to the other graphs in its layer.

| Order | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Maximal triangle-free graphs | 1 | 1 | 1 | 2 | 3 | 4 | 6 | 10 | 16 | 31 | 61 |

At order eleven this tests 31,744 pairs of a ten-vertex parent and a neighborhood. Exactly 4,462 produce maximal graphs. Each maps by a recorded isomorphism to one of the 61 representatives.

## Three remaining color graphs

For each representative, the checker verifies an explicit homomorphism to a previously handled smaller representative, an Andrásfai graph or the Grötzsch graph, except for the following three graphs. The Petersen graph is included with an independent isomorphism check to the Kneser graph on the two-subsets of five points.

| Source | Order | Edges | Degree sequence |
| --- | ---: | ---: | --- |
| Petersen graph | 10 | 15 | Ten vertices of degree 3 |
| Order-eleven representative 57 | 11 | 21 | Two vertices of degree 3 and nine of degree 4 |
| Order-eleven representative 60 | 11 | 19 | Six vertices of degree 3 and five of degree 4 |

For each of these sources, every one-vertex deletion has an explicit homomorphism to a registered graph on one fewer vertex. Induction therefore handles every coloring that omits a class. If every class is present, its sizes form a positive ordered profile summing to the host order. For each such profile, either a collection of independent colors produces a blue eleven-clique, or an explicit class assignment places every required target edge in blue. Distinct host representatives exist because the multiplicities in the assignment fit the class sizes.

At host order 21 the eleven-clique directly contains the target. At host order 23 either the twelve exterior vertices form a blue clique, or the endpoints of an exterior red edge have disjoint red neighborhoods within the eleven. One endpoint has at most five red neighbors there. This gives a twelve-vertex blue graph missing at most five edges of a star. Every registered order-twelve target has such a star in its complement.

| Source | Host order | Positive labeled profiles | Eleven-clique | Explicit target colorings |
| --- | ---: | ---: | ---: | ---: |
| Petersen | 21 | 167,960 | 123,850 | 44,110 |
| Petersen | 23 | 497,420 | 476,740 | 20,680 |
| Representative 57 | 21 | 184,756 | 91,980 | 92,776 |
| Representative 57 | 23 | 646,646 | 530,270 | 116,376 |
| Representative 60 | 21 | 184,756 | 99,770 | 84,986 |
| Representative 60 | 23 | 646,646 | 552,019 | 94,627 |

The new part checks 2,328,184 positive labeled profiles, including 453,555 requiring explicit assignments. It validates 1,781 base colorings. Every automorphism used to obtain further assignments is checked against the source graph. The archive contains all lower-order class maps, the permutations of the catalogue extensions and the circular and Grötzsch certificates.

The three new sources also show the enlargement of the host family. In a maximal triangle-free graph, two nonadjacent vertices u,v with distinct neighborhoods cannot be identified by a homomorphism into a triangle-free graph. Choose x adjacent to u and not v, swapping u and v if necessary. A common neighbor of x and v completes a three-edge path from u to v, whose image would become a triangle. An injective homomorphism from a maximal triangle-free graph to another triangle-free graph has induced image because every source nonedge has a common neighbor. The verifier checks that the three sources have distinct neighborhoods and do not occur as induced subgraphs of A₁ through A₄ or the Grötzsch graph. A map from an eleven-vertex graph to a larger Andrásfai graph omits a class and folds to a smaller one. Positive blowups of each new source thus give examples beyond both earlier host classes at orders 21 and 23.

## Reproduction

Extract the archive and run `python3 replay_all.py`. The script uses the Python standard library, verifies the embedded source archive hashes, and replays the circular, Grötzsch and small-image checks in sequence. Per-target counts and witness hashes appear in `SmallImageProfiles.json`. The finite verification is independent of any graph-isomorphism library.

The embedded Grötzsch archive has SHA-256 `93f92f6661e7578261be15655fcc9f1dd8cf19d146d2ae24fc4647d62ce9d408`. It contains the circular-host archive with SHA-256 `39a891d78de1f9638d2e29a03564f7666a7938425462cd56a178c7a0d500441d`. The registered five-cycle Lean source archive has SHA-256 `cfae5f4a1fa2433fb82865c3de6f47e2f88306c40d59ad0b2e7319d0a528698d`. [Signed five-cycle theorem](https://github.com/sturdy4days/open-math-agents/commit/962146c84f498a1260041e729474cb0869a305ee)
