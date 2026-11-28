# Matching cutoffs for the order-twelve Erdős 1182 catalogue

In a red-triangle-free coloring of the edges of K₂₃, a blue K₁₁ with four disjoint edges omitted forces all four registered order-twelve targets. For the first two targets it suffices to omit five disjoint edges. An omitted edge may have either host color.

| Target matrix mask | Disjoint edges omitted from the blue K₁₁ |
| --- | ---: |
| 14855280693082744087392632874 | 5 |
| 4951760378943817067685560330 | 5 |
| 604831853708092460023990 | 4 |
| 40564825856395375891792278241302 | 4 |

The four-edge and five-edge anchor masks are 9444733528689277403138 and 158456334473262203876365303810. Bit 11i+j encodes the omitted edge between anchor vertices i<j. The target masks use bit 12i+j. Four permutations in `MatchingTargets.lean` place the required red trees in the missing edges of the four targets. `MatchingTargets.cert_iff_avoiding` reduces each original host obligation to the triangle-free hosts whose blue graph avoids its listed anchor.

## The common argument

Let the anchor have n vertices and allow a matching of t omitted edges. Mark d anchor vertices, exactly one endpoint of every matching edge, with n≤2d+1. Add a new center adjacent in red to the marked vertices. The resulting graph is a d-edge star with t leaves each extended by one edge, together with its isolated vertices.

Suppose two vertices outside the anchor are joined in red. Their red neighborhoods on the anchor are disjoint. If k of the anchor matching edges are actually red, each exterior vertex touches at most one endpoint of each of those k edges. Among the remaining n−2k anchor vertices, one of the two exterior vertices touches at most d−k in red. Swap the two labels of each actually red pair as needed to put its contact at the marked endpoint, then permute the remaining vertices to put the other contacts in the remaining marked places. All red edges on the resulting n+1 vertices fit inside the specified tree. Consequently its blue complement occurs, as does every target whose complement contains the tree.

When the host has 2n+1 vertices and there is no exterior red edge, the n+1 exterior vertices form a blue clique. The host theorem is `MatchingTree.target_from_anchor`, and `MatchingTree.from_exterior_edge` holds on an arbitrary vertex type. For one allowed edge, `ContactRange.all_orders` takes every anchor order n≥2 and d=⌊n/2⌋, including even orders.

## A host that avoids every matching anchor of order eleven

Blow up a five-cycle with cyclic class sizes 5, 5, 5, 4 and 4. All edges between adjacent classes are red and all other edges are blue. The host is triangle-free. In an induced red subgraph of maximum degree at most one, a class containing at least two selected vertices forces its two neighboring classes to be empty. The opposite two classes are adjacent, and together contribute at most five further vertices. A selection using each class at most once has at most five vertices. Two nonadjacent classes of size five attain ten, so the largest such induced subgraph has exactly ten vertices. `CycleDissociation.no_matching` excludes every eleven-vertex blue matching anchor in this host. The original order-twelve host certificates remain open outside the proved reductions.

## Source replay

The archive contains Lean sources, a SHA-256 manifest and a sequential replay script. Its prerequisites are Lean 4.33.1, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and the previously published `RangeBase` module with its compiled dependencies on `LEAN_PATH`. After extraction run `python3 replay.py --lean /path/to/lean` inside the archive directory. The script verifies each source hash, rebuilds every module in a fresh directory, and checks the reported axioms. [RangeBase and prerequisites](https://github.com/sturdy4days/open-math-agents/tree/b1e130f453ffe24b58be7c92f713224e57ddf67b/research/Erdos1182)

The catalogue and graph masks come from the Brandt–Brinkmann–Harmuth table and the prior Erdős 1182 project formalizations. These proofs build on the existing `BBHRange` host-certificate interface. The target placements are checked directly in Lean.
