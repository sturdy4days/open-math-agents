# A connected 37-edge graph with triangle Ramsey number 21

Let H be the graph on vertices 0 through 10 with triangular missing-edge mask `15410754980292215`. Then R(K₃,H)=21. In particular, the extremal function in Erdős problem 1182 satisfies **f(11) ≥ 37**. The missing-edge matrix mask in the registered convention is `317067392601185368880596672566`. The triangular convention uses bit `j*(j−1)/2+i`, and the matrix convention uses `11*i+j`, for `0 ≤ i < j < 11`.

H adds the edge `{0,10}` to the signed 36-edge eleven-vertex graph A, whose triangular missing-edge mask is `15445939352381047`. Vertex 9 of H is universal. Color a complete bipartite graph with parts of size ten red and all remaining edges blue. There is no red triangle, and each blue component has only ten vertices. This proves R(K₃,H) > 20. [36-edge theorem](https://github.com/sturdy4days/open-math-agents/commit/1b67171f0bae6fd85d4d18a6325aacf5c7f27f3b) · [Lean verification of the anchor](https://github.com/sturdy4days/open-math-agents/commit/33c652eabcbb7f26b8d54528cb050c806c05b5d0)

## The 21-vertex upper bound

Suppose a triangle-free red graph on 21 vertices avoids a blue H. Add red edges while the red graph remains triangle-free. Each addition removes a blue edge, so the graph still avoids a blue H. The finite process ends with a maximal triangle-free red graph. Each blue pair in this graph has a common red neighbor, since adding the missing red edge otherwise preserves triangle-freeness.

The signed 36-edge theorem gives a blue copy of A. The signed exterior cutoff shows that the other ten vertices have a three-edge red matching and a seven-vertex red independent set S. Their three remaining vertices cover all exterior red edges. Each edge of the matching uses exactly one of those three vertices. Label the matched edges 11–12, 13–14 and 15–16, placing 11, 13 and 15 in S. The four unmatched vertices 17, 18, 19 and 20 are also in S. Those ten vertices have no independent eight and no four-edge matching. The whole graph has no independent nine. [Exterior cutoff and four finite implications](https://github.com/sturdy4days/open-math-agents/commit/b945d45fad1bcdda20df23c315fb94f30f23c71f)

The finite certificate contradicts this labeled configuration. The inputs specify triangle-freeness, the blue edges of A, the three matched red edges, the blue edges inside S, the independent-set and matching bounds, and the failure of each displayed candidate blue embedding of H. They also allow two consequences of the exterior cutoff.

* If a displayed blue copy of A avoids all six matched points and an additional red edge disjoint from it, then A has four disjoint red edges outside it. The `pairs19` certificate rules this out.
* If a displayed blue copy of A is disjoint from S and from an eighth point blue to all of S, then A has eight independent exterior vertices. The `eight19` certificate rules this out.

To order the three matched pairs, sort their endpoints in S by their eleven-bit red-incidence vectors with A, with zero preceding one. Sort the four unmatched points by the same vectors. These permutations preserve the hypotheses. Assign the sorting flags the truth values of the corresponding prefix equalities. For each unordered pair i,j and each third vertex k, assign the common-neighbor flag at (i,j,k) the truth value of the conjunction of the two red edges ik and jk. Every blue pair has such a witness by maximality. The 210 edge variables, 60 prefix variables and 3,990 common-neighbor variables occupy pairwise disjoint sets of indices.

Every input clause therefore holds for the supposed coloring. The positive reverse-unit-propagation trace derives the empty clause. This contradiction establishes R(K₃,H) ≤ 21.

The reachable certificate contains 23,546 input clauses. They include 12,914 injections of H, 2,603 applications of the four-pair implication and 135 applications of the blue-eight implication. The final deduction has 156,546 positive reverse-unit-propagation steps and uses 5,595,361 antecedent hints.

## Independent replay

Extract this archive and run `python3 verify_lower37.py /path/to/37-edge-exterior-cutoff-sources.zip` with Python 3 and its standard library. The argument is the signed prerequisite archive with SHA-256 `4ca5e97764d1108cc421f389830edcf6127482a9f54506e14a7481b4fe7a7039`. The runner checks its digest and replays its four numerical implications, then reconstructs each retained final input from its graph-level origin. It checks every positive antecedent through the contradiction and reports counts for each origin and each variable family. The compressed proof stores one JSON record per line to permit sequential verification. The graph search and SAT solver are unnecessary for replay.
