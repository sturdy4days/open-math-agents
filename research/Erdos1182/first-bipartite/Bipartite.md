# A sharp bipartite obstruction for the first order-eleven template

Let H be the 41-edge graph on vertices 0 through 10 whose missing edges are encoded by the integer 158495020111019088292975255562. For i < j, bit 11i+j is set precisely when ij is missing. Among all bipartite red graphs R on twenty vertices for which the blue complement contains no copy of H, the minimum number of red edges is **50**.

The connected triangle-Ramsey extremum on eleven vertices was established by Brandt, Brinkmann and Harmuth in Table 2 of *All Ramsey Numbers r(K₃,G) for Connected Graphs of Order 9* (1998). The result here concerns the minimum red edge count with the additional bipartite restriction on twenty-vertex obstructions for this specified H. [Original article](https://doi.org/10.37236/1345)

## Lower bound

An independent red set of size eleven is a blue clique and contains H. Both parts of any red bipartition therefore have size exactly ten. Vertex 1 of H has six neighbors, namely 3, 5, 6, 8, 9, 10. If some red vertex v has degree at most four, it has at least six blue neighbors in the opposite part. Send vertex 1 of H to v and its six neighbors to six of these blue neighbors. The other four vertices can fill the four remaining positions in the opposite part, since that entire part is blue. Thus avoiding H forces every red vertex to have degree at least five. The handshaking identity gives at least fifty red edges. More generally, one blue ten-clique suffices for the same edge bound, even if the other ten vertices have red edges among themselves. Each outside vertex needs at least five red neighbors in the clique. Equality forces all fifty edges to cross that cut, hence the red graph is bipartite.

## A fifty-edge construction

Use two copies of the residues modulo ten. A cross edge ij is blue when (i+j) modulo ten belongs to D = {4,5,7,8,9}. All other cross edges are red, and edges inside either part are blue. Every vertex has five red neighbors.

For a set A of residues, let C(A) be the set of common blue cross-neighbors. The following facts are finite checks over one, two or three residues.

| Size of A | Maximum size of C(A) |
| --- | --- |
| 1 | 5 |
| 2 | 3 |
| 3 | 2 |

For a pair A with three common neighbors, at most one vertex outside A has two neighbors in C(A). To see this directly, translate one of the pair to 0 and translate the opposite part with the reverse sign. Its partner must be 1 or 9. For partner 1, C(A) = {4,7,8}. Among these three pairs, only {7,8} has a common neighbor outside A, namely 7. For partner 9, C(A) = {5,8,9}. Only {8,9} has such a neighbor, namely 6.

Each embedding of H induces a cut of its vertices according to the two host parts. If one side is empty, eleven vertices would lie in a part of size ten. A copy of K₁,₆, K₂,₄ or K₃,₃ across a cut is also impossible by the displayed bounds, in either orientation. Enumerating the 2,048 ordered cuts leaves precisely the two orientations of the cut with side {1,3,5,8}. The verifier enumerates all cuts from the original row-major mask and checks these bounds directly.

On that remaining cut, vertices 6, 9 and 10 are all adjacent across the cut to both 1 and 3. Vertices 5 and 8 are distinct from 1 and 3. Vertex 5 is adjacent to 9 and 10, while 8 is adjacent to 6 and 10. This would give two different outside vertices with two neighbors each in the common neighborhood of the images of 1 and 3. The pair computation excludes that possibility. This proves avoidance and attains the lower bound.

## Reproduction

Run `python3 verify_bipartite.py` with the Python standard library. The check reads the graph definition directly from the original mask and uses no graph-isomorphism, Ramsey-enumeration, or SAT software.

## Which cyclic patterns attain fifty?

For any five-element red offset set X modulo ten, color a cross edge red when i+j belongs to X. Exactly **80 of the 252** offset sets yield an obstruction. They are the two affine orbits of {0,1,2,3,6} and {0,1,2,4,5}, each of size forty. Multiplication by a unit of the residues and translation of one host part induce the indicated isomorphisms.

The seven remaining orbits admit explicit blue copies of H, listed in `verify_cyclic.py`. Both avoiding orbits satisfy the same three common-neighborhood bounds. For the exceptional cut, fix the coordinate of vertex 10 at zero using opposite translations of the two host parts. Its four neighbors across the cut then have just 120 possible ordered placements. For each placement, the remaining six vertices have neighbor sets among the nine unused coordinates. In both avoiding cases the verifier finds a subset of these six vertices with fewer possible positions than its size. Run `python3 verify_cyclic.py` to check the nine orbit representatives and count all 252 labeled offset sets.

## Lean replay

Extract `BipartiteProof.tar.gz` and run `sha256sum -c SHA256SUMS` in the extracted directory. Use `python3 replay_bipartite.py --lean /path/to/lean --mathlib-path "$LEAN_PATH"` with Lean and Mathlib v4.33.1. A value for `LEAN_PATH` can be obtained with `lake env printenv LEAN_PATH` in the pinned Mathlib project. The replay copies source files into a clean build directory. The final theorems are `FirstBipartite.exact_minimum`, `FirstBipartite.exact_clique_minimum`, and `FirstBipartite.equality_bipartite`. The optional `RegisteredFirst.lean` identifies the original table entry directly and uses the published `RangeBase` module from the companion Ramsey packet. The cyclic classification has its own Python verifier.
