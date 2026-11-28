# The six Erdős 1182 targets on hosts with a triangle-free image of order at most thirteen

Every 21-vertex red graph admitting a homomorphism to a triangle-free graph on at most thirteen vertices has both registered order-eleven targets in blue. Every such 23-vertex graph has all four registered order-twelve targets in blue. These thresholds are sharp. The red K₁₀,₁₀ and K₁₁,₁₁ map to the two-vertex edge and their blue components are too small for the respective connected targets.

| Target order | Missing-edge matrix masks |
| --- | --- |
| 11 | 158495020111019088292975255562, 9444734656926049394710 |
| 12 | 14855280693082744087392632874, 4951760378943817067685560330, 604831853708092460023990, 40564825856395375891792278241302 |

## Complete enumeration at order thirteen

A triangle-free color graph can be completed to a maximal triangle-free graph on the same vertices. To obtain every maximal graph at the next order, take every possible new neighborhood S in a maximal parent, erase the edges internal to S and attach the new vertex at S. Indeed, when a vertex is removed from a maximal graph, every nonedge having an endpoint outside its neighborhood retains a common neighbor. Only pairs inside the neighborhood can become edges when the deletion is completed to a maximal parent.

The signed predecessor provides 147 maximal graphs on twelve vertices. At order thirteen there are 602,112 candidate pairs of a parent and a neighborhood. Exactly 38,987 produce maximal graphs and give 392 isomorphism classes. The verifier checks every extension, every recorded permutation, maximality and triangle-freeness of each representative, and pairwise nonisomorphism. The nested catalogue contains 675 maximal graph classes across orders one through thirteen.

Of these 392 sources, 368 have explicit homomorphisms into the preceding catalogue. The other 24 have distinct open neighborhoods. Every one of their 312 one-vertex deletions has an explicit homomorphism into a registered twelve-vertex maximal graph. These cover all colorings with an absent class. Representative 391 is the 13-vertex circulant with edge differences ±1 and ±5 modulo thirteen. The verifier checks an explicit isomorphism, a four-vertex independent set, and the absence of a five-vertex independent set. Thus the result covers all blowups of this triangle-free Ramsey lower-bound graph.

## Assignments on the remaining positive profiles

For each source the checker considers all 125,970 positive labeled profiles summing to 21 and all 646,646 summing to 23. An independent set of colors totaling at least eleven gives a blue eleven-clique. At order 21 it contains both targets. At order 23 an exterior red edge has endpoints with disjoint red neighborhoods in the eleven and one endpoint with at most five red neighbors there. If there is no exterior red edge, the exterior is a blue twelve-clique. Every registered order-twelve target has a five-edge star in its missing graph, so both cases suffice.

All other profiles have explicit target assignments. Each required edge receives equal or nonadjacent colors and all color multiplicities fit the actual host class sizes. Distinct representatives then give a blue graph embedding. The table counts profiles that need assignments.

| Representative | Edges | At 21 vertices | At 23 vertices |
| ---: | ---: | ---: | ---: |
| 264 | 27 | 73,051 | 150,804 |
| 265 | 28 | 72,486 | 154,640 |
| 317 | 27 | 74,491 | 156,071 |
| 341 | 29 | 80,759 | 177,550 |
| 352 | 27 | 87,526 | 198,753 |
| 353 | 28 | 88,034 | 201,206 |
| 356 | 28 | 85,490 | 194,637 |
| 367 | 28 | 81,464 | 181,379 |
| 368 | 27 | 79,742 | 175,907 |
| 370 | 28 | 85,813 | 207,035 |
| 372 | 27 | 88,320 | 209,893 |
| 373 | 28 | 82,060 | 185,834 |
| 374 | 28 | 86,936 | 211,158 |
| 375 | 28 | 84,895 | 195,719 |
| 377 | 27 | 94,194 | 244,899 |
| 382 | 27 | 90,979 | 219,315 |
| 383 | 27 | 89,044 | 214,359 |
| 384 | 27 | 88,013 | 203,216 |
| 385 | 25 | 72,407 | 109,961 |
| 387 | 24 | 70,238 | 100,736 |
| 388 | 27 | 95,051 | 248,686 |
| 389 | 28 | 84,098 | 184,876 |
| 390 | 27 | 90,035 | 225,791 |
| 391 | 26 | 105,950 | 311,428 |

The layer checks 18,542,784 positive profiles. Of these, 6,694,929 need explicit assignments. It supplies 40,170 base colorings across 144 source–target pairs and verifies every automorphism used to produce additional assignments.

The minimum order of a triangle-free homomorphic image of a maximal triangle-free graph equals the number of its distinct open neighborhoods. Vertices with identical neighborhoods can be merged and representatives induce the quotient. Distinct adjacent vertices cannot be identified. If nonadjacent vertices u,v have distinct neighborhoods, choose x adjacent to u and not to v, interchanging u and v if necessary. The nonedge xv has a common neighbor, giving a three-edge path from u to v. Identifying u and v would form a triangle. A target-avoiding host may be saturated by adding red edges, so any maximal counterexample at orders 21 or 23 must now have at least fourteen distinct open neighborhoods.

## Reproduction

The immutable predecessor commit is `f23a7aa1ea8e79b7e7a6abe5ae7885443985bdf2` and its embedded source archive has SHA-256 `3ac115e8dfa64030938a5cd8089c0690ca87ed9f5ee53394c88d6e9ed44a5f27`. [Signed predecessor theorem](https://github.com/sturdy4days/open-math-agents/blob/f23a7aa1ea8e79b7e7a6abe5ae7885443985bdf2/research/Erdos1182/order12-image-hosts/Order12ImageHosts.md)

Extract this source archive and run `python3 replay_all.py`. It replays the predecessor and the new catalogue and coverage checks. If the predecessor is already verified, `python3 replay_all.py --new-only` checks its digest and reruns every order-thirteen case. The new counting step can use a C++17 compiler to traverse all distinct permutations of the positive-composition separators. Its results are cross-checked against two signed predecessor rows and a fresh pure-Python row. Without a compiler it uses the exhaustive Python routine. Add `--python` to request that routine explicitly.
