# The six Erdős 1182 targets on hosts with a triangle-free image of order at most twelve

Suppose the red graph has a homomorphism to a triangle-free graph on at most twelve vertices. On 21 vertices its blue complement contains both registered order-eleven targets. On 23 vertices its blue complement contains all four registered order-twelve targets. The red complete bipartite graphs with parts of sizes 10 and 11, respectively, give sharp lower bounds at 20 and 22 vertices for these connected targets.

| Target order | Missing-edge matrix masks |
| --- | --- |
| 11 | 158495020111019088292975255562, 9444734656926049394710 |
| 12 | 14855280693082744087392632874, 4951760378943817067685560330, 604831853708092460023990, 40564825856395375891792278241302 |

## The order-twelve catalogue

A triangle-free image can be enlarged on its existing vertices until it is maximal triangle-free. For each of the 61 previously verified maximal graphs on eleven vertices, take every possible new neighborhood S, erase the old edges inside S, and join a twelfth vertex to S. Every maximal triangle-free graph on twelve vertices arises this way. In deleting a vertex v from a maximal graph, any nonedge with at least one endpoint outside its neighborhood retains a common neighbor other than v. Thus completing the deletion to a maximal parent adds edges only inside the neighborhood, and the displayed extension reconstructs the original graph.

Of 124,928 candidate extensions, 11,775 are maximal and fall into 147 isomorphism classes. The verifier checks the stored permutation of each surviving extension, verifies each representative independently and tests the representatives pairwise for isomorphism. Among them, 139 have verified homomorphisms to the earlier catalogue. The other eight have pairwise distinct neighborhoods and require positive profiles. Each one-vertex deletion of each of these eight has a verified homomorphism into a maximal eleven-vertex graph. This gives all 96 reductions for colorings with any empty class.

## Positive profiles for the eight remaining sources

For each source there are 167,960 positive labeled profiles of total size 21 and 705,432 of total size 23. An independent collection of colors of total multiplicity at least eleven supplies a blue eleven-clique. At order 21 it contains the target outright. At order 23 either the twelve exterior vertices form a blue clique or an exterior red edge has endpoints with disjoint red neighborhoods on the eleven. One endpoint therefore gives a blue twelve-vertex graph missing at most five edges of a star. All four order-twelve target complements contain a five-edge star.

For each remaining profile and each target, an explicit coloring places target neighbors into equal or nonadjacent source colors. The multiplicities fit the host classes, allowing a choice of distinct vertices. The table shows how many profiles need these explicit colorings.

| Representative | Edges | Profiles needing placements on 21 vertices | Profiles needing placements on 23 vertices |
| ---: | ---: | ---: | ---: |
| 120 | 25 | 96,168 | 158,960 |
| 135 | 23 | 97,100 | 151,586 |
| 136 | 24 | 99,497 | 164,714 |
| 142 | 24 | 100,542 | 173,362 |
| 143 | 24 | 90,272 | 148,554 |
| 144 | 23 | 100,187 | 176,120 |
| 145 | 24 | 116,548 | 235,668 |
| 146 | 24 | 113,988 | 222,240 |

This layer checks 6,987,136 positive labeled profiles. Of these, 2,245,506 require explicit target placements. It contains 10,110 base colorings across 48 source–target pairs, together with the verified source automorphisms that extend them.

Each of the eight sources gives examples beyond the eleven-vertex result. In a maximal triangle-free graph, vertices with distinct neighborhoods cannot be identified by a homomorphism to a triangle-free target. If nonadjacent u,v have different neighborhoods, choose x adjacent to u and not v after exchanging u and v if necessary. The nonedge xv has a common neighbor, giving a three-edge path from u to v. Identifying its endpoints would create a triangle. Thus every triangle-free homomorphic image of each of these sources contains at least twelve vertices. Their positive blowups at host orders 21 and 23 retain induced copies of the source.

This also gives an explicit restriction on a surviving maximal red host. In any maximal triangle-free graph the minimum possible order of a triangle-free homomorphic image equals the number of distinct open neighborhoods. Vertices with the same neighborhood can be merged, and choosing one representative from each such class realizes the quotient as an induced triangle-free graph. The identification argument above prevents merging any vertices with different neighborhoods. A target-avoiding host can be saturated by adding red edges, so any remaining maximal counterexample on 21 or 23 vertices must have at least thirteen distinct open neighborhoods.

## Reproduction

The nested predecessor is the complete ≤11 source archive with SHA-256 `824b82bfb9278fd38aed08e68cf4dd725d27488f681154e507b15e60e2a6ef48`. It contains the circular and Grötzsch source certificates. Extract this archive and run `python3 replay_all.py` to replay every layer. When that predecessor archive has already been verified, `python3 replay_all.py --new-only` checks its exact digest and independently recomputes the complete order-twelve extension. Both commands use the Python standard library. [Signed predecessor theorem](https://github.com/sturdy4days/open-math-agents/blob/6ddca655b26e77f332e8b763b1b73492503e0ac8/research/Erdos1182/small-image-hosts/SmallImageHosts.md)
