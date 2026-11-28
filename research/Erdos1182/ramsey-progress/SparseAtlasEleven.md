# Sparse placement for Erdős problem 1182

Every connected eleven-vertex graph with at most 23 edges embeds in at least one of the two registered eleven-vertex templates.

The proof recursively deletes a maximum-degree vertex. Catalogue transitions give either an explicit isomorphism to a remaining graph or an embedding of a missing-edge pattern. The eleven-vertex intermediate calculation checks 1,510 parent graphs, 11,454 maps and 401,006 possible neighborhoods. Its final step uses the previously certified cover for the eighteen remaining parents.

The certificate uses Lean's kernel for the finite checks. The bit-vector inclusion theorem verifies many neighborhood cases with a single arithmetic comparison. The public endpoint is SparseAtlas.sparse_eleven in FinalOrder11.lean.

The graph templates and table are due to Stephan Brandt, Gunnar Brinkmann and Thomas Harmuth. The matrix coding follows Left to Solve reductions by @physbuzz and @sturdy4days. The archive includes SparsePlacement.lean, first published at 3d4b75bf9a53c19e23e004cd6a3c3b555f070166. The eight-vertex intermediate classification appeared at c233006ab4d3a04f3688610c21816ded3aa3a94b.

## Replay

Use Lean 4.33.1, Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474 and Formal Conjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53. Build the pinned FormalConjectures.ErdosProblems.«1182» module, then extract the archive into an empty directory. From the pinned Formal Conjectures project run:

```
lake env python /path/to/extracted/replay.py
```

The script verifies the source hashes and recompiles the modules in order. The accompanying report records the module-level source and object checksums and axiom audits.
