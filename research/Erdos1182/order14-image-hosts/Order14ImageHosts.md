# The six Erdős 1182 targets on hosts with a triangle-free image of order at most fourteen

Every triangle-free red graph on 21 vertices admitting a homomorphism to a triangle-free graph on at most fourteen vertices contains both registered eleven-vertex targets in its blue complement. Every such red graph on 23 vertices contains all four registered twelve-vertex targets. The red complete bipartite graphs with parts of size ten and eleven, respectively, show that both vertex thresholds are sharp.

| Target order | Missing-edge matrix masks |
| --- | --- |
| 11 | 158495020111019088292975255562, 9444734656926049394710 |
| 12 | 14855280693082744087392632874, 4951760378943817067685560330, 604831853708092460023990, 40564825856395375891792278241302 |

## The fourteen-vertex catalogue

Take each of the 392 maximal triangle-free graphs on thirteen vertices, choose a set S, delete red edges internal to S and attach a new vertex with red neighborhood S. Every fourteen-vertex maximal triangle-free graph occurs. Indeed, delete a vertex of the desired graph and extend the remaining graph to a maximal triangle-free parent. Every nonedge having an endpoint outside the deleted neighborhood retains a common neighbor. All edges newly inserted by completion therefore belong to S and are removed by the extension operation. [Signed thirteen-vertex catalogue](https://github.com/sturdy4days/open-math-agents/blob/f7695d8889cce7e01870deab8dedb234c4a6a03e/research/Erdos1182/order13-image-hosts/Order13ImageHosts.md)

Of 3,211,264 labeled extension operations, 123,959 give maximal graphs. The supplied permutations identify 1,274 isomorphism classes. The verifier independently enumerates all parent neighborhoods, checks every identification, and confirms pairwise nonisomorphism of the representatives. The 1,183 representatives having repeated neighborhoods map into preceding layers. Each of the other 91 representatives has fourteen distinct neighborhoods. For every single-vertex deletion in this group an explicit homomorphism to the thirteen-vertex catalogue handles graphs whose color class at that vertex is empty.

## Positive class sizes

For a color graph with fourteen occupied classes, there are 77,520 positive labeled profiles totaling 21 and 497,420 totaling 23. For each profile the checker either finds an independent set of colors with total multiplicity at least eleven or verifies an assignment for every required target. In the latter case each target edge goes to equal or nonadjacent colors, and the number of target vertices assigned to each color respects its capacity. Choosing distinct representatives in each host color class yields the blue embeddings.

At order 21 an independent eleven-set is already sufficient. At order 23 the other twelve vertices are a blue clique or contain a red edge. Its two endpoints have disjoint red neighborhoods in the eleven-set, so one has at most five red contacts there. The missing edges of each twelve-vertex target contain a five-leaf star, giving an embedding on those twelve vertices.

The check covers 52,319,540 positive profiles in total. Explicit assignments handle 22,442,447 of them. The certificate contains 175,997 base assignments for 546 target and color-graph pairs together with the color permutations used to produce more assignments. All automorphisms and all assignment capacity conditions are verified.

A maximal triangle-free graph can identify vertices with identical open neighborhoods. Distinct nonadjacent vertices u,v with different neighborhoods cannot be identified by a homomorphism to a triangle-free graph. Indeed, choose x adjacent to u and nonadjacent to v, interchanging u and v if needed. The nonedge xv has a common neighbor and therefore u and v are the ends of a three-edge walk. Identifying them would produce a triangle. A maximal counterexample to any of the six registered targets must therefore have at least fifteen distinct open neighborhoods.

## Reproduction

Extract the archive and run `python3 replay_all.py`. The verifier checks the pinned thirteen-vertex archive and all fourteen-vertex witnesses. Use `--new-only` after verifying the predecessor independently. The exhaustive positive-profile check supports a C++17 accelerator and a Python-only implementation via `--python`. It compares the accelerated checker against two signed predecessor results and one fresh pure-Python profile row. The individual counts and all source digests are included in the reports.
