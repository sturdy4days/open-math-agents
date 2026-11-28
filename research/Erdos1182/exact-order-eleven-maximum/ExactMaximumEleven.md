# An independently checkable certificate for f(11) = 41

Every triangle-free graph on 21 vertices has in its complement the connected 41-edge graph T with registered missing-edge matrix mask `158495020111019088292975255562`. The complete bipartite red graph with two ten-vertex parts has a blue complement consisting of two disjoint ten-cliques, so it does not contain T. Thus R(K₃,T)=21. This supplies the lower bound f(11)≥41. The previously kernel-checked eight-host obstruction gives f(11)≤41, proving equality in the notation of Erdős problem 1182. Brandt, Brinkmann and Harmuth previously reported the value. [Lean upper-bound archive](https://github.com/sturdy4days/open-math-agents/tree/1a08bcf2ca9c68ffebb9cc7e1e1b8c7fa721cc15/research/Erdos1182) · [Brandt, Brinkmann and Harmuth, 1998](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v5i1r7)

Attaching k triangles, each sharing a single existing vertex, gives a connected triangle-good graph on 11+2k vertices with 41+3k edges. Adding one pendant vertex handles 12+2k vertices with 42+3k edges. In particular f(12)≥42, and f(n)≥⌈3n/2⌉+24 for every n≥11. [Triangle and pendant attachments](https://github.com/sturdy4days/open-math-agents/tree/b5312f8b4c799787a2ed895a617f632fbe86208f/research/Erdos1182/triangle-attachments)

The computer certificate consists of 1,464,589 explicit blue injections and 192,868 explicit isomorphisms in the extensions of 67,190 candidate parents from orders zero through twenty. The last level contains 127 parents. All 6,216 admissible extensions of those parents have a blue T. The 21-vertex inventory is empty. The finite coverage and its certificates are checked in standalone C++17. The cited upper bound and the abstract priority-extension argument also have separate Lean proofs. [Lean proof of the extension induction](https://github.com/sturdy4days/open-math-agents/tree/f37cc90ff29ad0c47f3fba8af3cb06608b8173a8/research/Erdos1182/order-ten)

## Why the induction covers all triangle-free hosts

Any triangle-free red graph may be enlarged on its vertex set to a maximal triangle-free graph. A blue placement in the enlargement remains a blue placement in the original graph. For a maximal red graph F, delete a vertex v and complete F−v to a maximal triangle-free parent P. Put S=N(v). Every nonedge of F−v with an endpoint outside S retains a common neighbor after removing v, so every edge added by completion has both endpoints in S. Recover F by erasing the red edges of P internal to S and adjoining v with red neighborhood S. Any blue copy in P would survive in F.

At each positive order one may choose v by the following rule.

1. If F has vertices with equal open neighborhoods, delete one of them. A surviving twin can replace every common-neighbor witness lost on deletion. The deletion is already maximal, and S is an old vertex neighborhood in P.
2. Otherwise, if some vertex can be deleted while retaining maximality, choose it. The child is twin-free and S is independent in P.
3. Otherwise choose a minimum-degree vertex. The child is twin-free. Each vertex is the sole common neighbor of some nonadjacent pair, since deleting it destroys maximality.

Starting at the empty graph, the verifier checks that every priority augmentation is either isomorphic to a listed next parent or already contains the target. An unlisted counterexample would therefore require an unlisted counterexample one order earlier. A supplied parent list may overestimate the number of exceptions without weakening this implication.

## Independent decoding and replay

Place the four `first-*.zip` files beside `first-manifest.json`, `replay.py` and `replay.cpp`. Run `python3 replay.py first` with Python 3 and a C++17 compiler. The script verifies each archive hash, extracts its files into a new temporary directory, builds the verifier, and checks the 21 consecutive level totals. A vertex pair i<j is a missing target edge when bit 11i+j of the registered mask is set. The script also checks the triangular encoding, all 41 edges and connectivity.

For each parent, a proof row names an old neighborhood S and gives either the eleven target labels or a permutation identifying the child with a named next graph. The verifier checks every required blue edge and every adjacency of each alleged isomorphism. It then independently checks that every admissible neighborhood has a row. It may omit larger non-independent sets from the minimum-degree branch because an old minimum-degree vertex gains at most one incident edge. When at least three old vertices have the same open neighborhood, two have equal membership in S and remain twins, so a priority root must be a clone. With exactly two old twins, a twin-free child must split their memberships. The checker tests larger independent sets separately.

Generation used the authors' `triangleramsey` inventories, nauty label suggestions and a separate blue-subgraph search. The verifier runs offline and checks graph6 matrices, permutations, injections and neighborhood coverage directly. [Triangle Ramsey generator](https://caagt.ugent.be/triangleramsey/)
