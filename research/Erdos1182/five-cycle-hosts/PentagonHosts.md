# Five-cycle host reductions for the order-eleven and order-twelve Erdős 1182 targets

Let C be a graph on 23 vertices that admits a graph homomorphism to the five-cycle. The complement of C contains K₁₂ with the ten edges of K₂,₅ removed. In particular all four registered order-twelve targets occur in blue. This applies to the balanced five-cycle blowup whose largest induced red subgraph of maximum degree one has order ten.

The five inverse images of the cycle vertices form independent classes. Vertices of C joined by a red edge must lie in adjacent classes. If a pair of nonadjacent classes contains eleven vertices in total or more, their union contains a blue K₁₁. The one-missing-edge theorem then forces the blue complement of K₂,₅ on twelve vertices, since K₂,₅ contains a five-edge star with one leaf extended.

Otherwise each nonadjacent pair has at most ten vertices in total. Every class has at least three vertices because its four other classes split into two nonadjacent pairs. The five nonadjacent pair totals sum to 46, so some such pair totals exactly ten. Take all vertices in this pair of classes U and V, with U the smaller, and two vertices in the class W that is distinct from U and nonadjacent to V. The only possible red edges among the twelve run between W and U, with |U|≤5. Thus their red graph fits inside K₂,₅.

In the four target complements, two vertices with five common neighbors give the following explicit copies of K₂,₅. Labels start at zero.

| Target mask | Two vertices | Five common neighbors |
| --- | --- | --- |
| 14855280693082744087392632874 | 3, 5 | 0, 2, 4, 6, 7 |
| 4951760378943817067685560330 | 2, 4 | 1, 3, 5, 9, 10 |
| 604831853708092460023990 | 0, 3 | 1, 2, 4, 5, 7 |
| 40564825856395375891792278241302 | 1, 4 | 0, 2, 3, 5, 6 |

`PentagonTargets.cert_iff_both` reduces each remaining host obligation to triangle-free graphs that do not map to the five-cycle and lack the previously registered blue matching anchor. The full order-twelve table still requires the remaining hosts and sparse placements.

## The two order-eleven targets

Every graph on 21 vertices admitting a homomorphism to C₅ contains the blue complement of K₂,₄ on eleven vertices. The first target’s missing graph has common neighbors 0, 2, 4 and 7 at vertices 1 and 3. The second has common neighbors 0, 3, 5 and 6 at vertices 2 and 4. These give the required four-neighbor bipartite subgraphs for target masks 158495020111019088292975255562 and 9444734656926049394710. Both conclusions also use Mathlib’s standard `cycleGraph 5` directly.

Two nonadjacent classes totaling at least eleven yield a blue clique. If every such pair totals at most nine, the five pair totals sum to 42, and some pair totals nine. Each class has size at least three because the other four partition into two nonadjacent pairs. Use the two classes totaling nine and two further vertices adjacent only to the smaller class, whose size is at most four. The resulting red edges fit inside K₂,₄.

The remaining case has a nonadjacent pair totaling ten and all classes have size at least one. If the smaller of the pair has size at most four, one further vertex adjacent only to that class suffices. For a pair of classes of size five, take four vertices from one, five from the other and two vertices from the class adjacent only to the first, whenever that last class has size at least two. Either orientation of the pair works. If both classes available for those two vertices have size one, the fifth class has size nine and is nonadjacent to both singletons. Those eleven vertices have at most one red edge. `Capacity21.cover` checks the resulting five-class integer inequality.

## Optimality of the two rectangles

For each host order, reducing the larger side of the missing rectangle by one makes the universal containment statement false. In the order-23 blowup with class sizes 5, 5, 5, 4 and 4, any red independent set of size ten occupies two complete nonadjacent classes of size five. Every outside vertex has at least five red neighbors in that set. A blue K₁₂−K₂,₄ would have a ten-vertex blue clique and two outside vertices, each with at most four red neighbors in the clique.

In the order-21 blowup with cyclic class sizes 5, 4, 4, 4 and 4, an independent nine-set occupies two complete nonadjacent classes of sizes five and four. Every exterior vertex has at least four red neighbors in the set, ruling out a blue K₁₁−K₂,₃. The sharpness statements use masks 245820 and 57372, respectively.

The archive includes the source prerequisites for these reductions above `RangeBase`, SHA-256 hashes and a sequential replay script. Use Lean 4.33.1, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` and Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. With `RangeBase.olean` and its dependencies on `LEAN_PATH`, extract the archive and run `python3 replay.py --lean /path/to/lean` from the extracted directory. [RangeBase and prerequisites](https://github.com/sturdy4days/open-math-agents/tree/b1e130f453ffe24b58be7c92f713224e57ddf67b/research/Erdos1182)
