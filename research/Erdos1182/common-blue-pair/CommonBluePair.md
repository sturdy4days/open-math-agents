# Seventeen common blue neighbors force the four registered twelve-vertex targets

Let C be a red triangle-free graph on 23 vertices. Suppose distinct vertices x,y have at least seventeen other vertices blue to both. Then C's blue complement contains each of the four registered twelve-vertex targets. The pair xy can have either color.

For pruning a search, count only common blue neighbors distinct from the pair. Testing seventeen suffices as soon as the search preserves blue edges already present between earlier vertices and its final host has 23 vertices. In a target-avoiding red graph, every red edge xy must have deg(x)+deg(y)≥7, since adjacent red vertices have disjoint external red neighborhoods. For a blue pair, its red neighborhoods must cover at least five vertices. In particular at most one vertex can have red degree at most two.

The registered omitted-edge matrix masks are 14855280693082744087392632874, 4951760378943817067685560330, 604831853708092460023990, and 40564825856395375891792278241302. Pair i<j is at bit 12i+j. The numbers of required edges are 49, 49, 48, and 48.

Choose seventeen common blue neighbors B. Complete the red graph on B alone to a maximal triangle-free graph M. Its blue edges are also blue in the original B. The verifier reads the complete published order-17 maximal triangle-free catalogue (164,796 rows) and checks explicit placements. Catalogue completeness is the external enumeration input. [House of Graphs](https://houseofgraphs.org/MTF)

Two types of placements furnish immediate conclusions. If M's blue complement contains a target after deleting a nonadjacent pair of target vertices, map the missing vertices to x,y. If nine vertices in B induce a red matching of at most three edges in M, joining x,y gives eleven vertices that induce a red matching of at most four edges in C. Such an eleven-point anchor forces all four targets. The signed result also permits five matching edges for each of the first two targets. [Matching cutoffs and Lean proof](https://github.com/sturdy4days/open-math-agents/blob/6c05e542bfe616c375fd70d8dd544c2b8bd6a40f/research/Erdos1182/matching-anchors/MatchingCutoffs.md)

|Target, in mask order|Flagged catalogue rows|Local cases|
|---:|---:|---:|
|1|22|44|
|2|13|26|
|3|8|16|
|4|2|4|

For each flagged row pick one additional vertex z outside B,x,y. The red graph on x,y,z can be completed to a red two-edge path. Up to swapping x and y, its center is x or z. Adding these red edges has no interaction with B that could create a triangle, since x,y are blue to B. The local graph need only preserve all blue placements that we prove in it when passing back to the original host.

Record a free red-contact bit cᵢ for every pair z–i with i in B. Within B include precisely the red edges ij of M for which cᵢ and cⱼ are not both red. This can only add red to the original graph, because the original was triangle-free. The local blue graph is therefore a subgraph of the original blue graph on these twenty points. If i,j are open-neighborhood twins in M their contacts can be put in nondecreasing order by relabeling.

For each possible marked path, the verifier reconstructs the SAT input from its graph origins. Internal-edge clauses encode rᵢⱼ ↔ ¬(cᵢ ∧ cⱼ) on edges of M. Prefix clauses express the contact ordering of twins. Each other clause verifies either an injective blue target placement or an eleven-point anchor with a permitted disjoint set of omitted edges, and requires at least one of its required edges red. Every row would hold in a normalized local graph avoiding both outcomes. The independent positive-RUP replay derives the empty clause in all 90 cases. A verified target or anchor in the completed local graph remains present in C.

Run `python3 pair_rup.py` from the extracted archive using Python 3 with assertions enabled. It checks the exact source hash and manifest, all 164,796 rows, every target mask and graph origin, the two marked path representatives, and all positive hints. No solver or network access is required.
