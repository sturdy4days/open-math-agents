# Eight-vertex classification for the sparse order-eleven placement

Every simple graph on eight vertices satisfying e ≤ 10 and e + 3·deg(v) ≤ 23 at every vertex v is isomorphic to one of 1,174 explicitly listed graphs. Here e is the edge count. These conditions hold after three maximum-degree deletions in the eleven-vertex placement problem for Erdős 1182. The statement applies to any finite eight-element vertex type.

The public theorem SparseAtlas.catalogue_eight gives the isomorphism. The endpoint SparseAtlas.eight_catalogue_size proves that the list has exactly 1,174 entries by kernel computation. The result counts list entries. The certificate does not require uniqueness of an isomorphism or pairwise nonisomorphism of the entries.

The source verifies the degree and edge counts, every admissible attachment, its map, and the graph-theoretic induction from one through eight vertices. The final transition has 136 seven-vertex parents and 4,722 relabelling rows, divided between seventeen proof modules. A template placement before order nine would require an injection from at least nine vertices. This rules out the template alternative at order eight. In the full eleven-vertex calculation, two intermediate transitions remain after this classification.

The sparse templates and table are due to Stephan Brandt, Gunnar Brinkmann and Thomas Harmuth. The matrix encoding follows the Left to Solve reductions by @physbuzz and @sturdy4days. The archive includes the signed SparsePlacement.lean from commit 3d4b75bf9a53c19e23e004cd6a3c3b555f070166 and the extension and catalogue proofs that depend on it.

## Replay

Use Lean 4.33.1, Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474 and Formal Conjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53. Build the pinned FormalConjectures.ErdosProblems.«1182» module and extract the archive into an empty directory. Run the following command from the pinned Formal Conjectures project, supplying the extracted script's path.

```
lake env python /path/to/extracted/replay.py
```

The replay script checks each source hash and recompiles every module in dependency order. The verification report records each checked source, object digest and axiom audit. The two endpoints are defined in EightCatalogue.lean. Sparse11Data.lean contains the explicit graph list Level08Parents.
