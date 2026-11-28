# Sparse placement at the last vertex

Lean verifies the final vertex extension in both sparse placement calculations for the small-values table in Erdős 1182.

- **Order eleven.** Suppose deleting a vertex from a connected graph with at most 23 edges leaves one of the 18 specified ten-vertex graphs, up to isomorphism. The entire graph embeds in one of the two 41-edge Brandt–Brinkmann–Harmuth templates. Of the 409 certificate rows, 389 give an explicit vertex relabelling and 20 give a cut that would disconnect the graph. They cover every neighborhood of the last vertex compatible with the remaining edge budget.
- **Order twelve.** Suppose an eleven-vertex induced subgraph is the specified 19-edge graph. Every extension with at most 23 total edges embeds in the 48-edge template whose mask is 40564825856395375891792278241302. Among five distinguished vertices, the new vertex can have at most four neighbors. Each of the five possible missing edges has a certified placement. This holds for disconnected graphs too.

The proof also gives the deletion rule that precedes these cases. Write e for the current edge count and r for the number of deletions already made. If e + r·deg(u) ≤ 23 for every vertex u, deleting a maximum-degree vertex produces a graph with e′ + (r+1)·deg(u) ≤ 23 for every remaining u. The handshake identity verifies the successive edge cutoffs at every order of both tables. The same source proves that each graph with at most 23 edges has a single nested sequence of maximum-degree deletions realizing all of its table’s bounds. The still-open step in these sparse placement arguments is to certify all earlier catalogue transitions leading to the specified parents.

The relabelling-invariant Lean endpoints are `SparsePlacement.eleven_after_relabel` and `SparsePlacement.twelve_after_relabel`. The parent masks record edges of the sparse original graph in triangular order 01, 02, 12, 03, 13, 23 and so on. The official template masks record missing edges in the matrix convention of the R2 reduction. The source contains all placement and cut rows.

Use Lean 4.33.1, Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. From the pinned Formal Conjectures project, build `FormalConjectures.ErdosProblems.«1182»` and run `lake env lean /path/to/SparsePlacement.lean`.

The table and template graphs are due to Stephan Brandt, Gunnar Brinkmann and Thomas Harmuth. The matrix encoding follows the prior Left to Solve reductions by @physbuzz and @sturdy4days. The cover and deletion proofs here formalize partial steps on the registered table. [Brandt, Brinkmann and Harmuth, 1998](https://doi.org/10.37236/1345) · [Erdős problem 1182](https://www.erdosproblems.com/1182)
