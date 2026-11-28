# A 36-edge triangle-good graph on eleven vertices

The Lean theorem `H36Value.exact_ramsey` establishes that the Ramsey number of a triangle against the specified 36-edge graph is 21. Its missing-edge mask in the registered eleven-vertex matrix convention is `317067392601185368880596673590`. Thus `36 ≤ Erdos1182.f 11`, and adding a pendant edge gives `37 ≤ Erdos1182.f 12`. The graph attachment theorem also yields `(3*n+1)/2 + 19 ≤ Erdos1182.f n` for every `n ≥ 11`, with natural-number division.

The proof starts with the previously certified ten-vertex anchor. It analyzes the remaining eleven vertices using three disjoint red pairs, an independent nine-set, and a finite certificate for the remaining labelings. Lean verifies the graph interpretations, the finite refutations and the assembly. `AuditH36.lean` lists the public endpoints and reports their axioms.

## Reproduce

Use Lean 4.33.1, Python 3.11 or newer, and Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its pinned mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Build the pinned article module `FormalConjectures.ErdosProblems.«1182»`. The registered R2 source has SHA-256 `a39b5a5695c95f51d95605e13c3079e323a015e65f3b8c226f05f2a9b58dc745`.

Rebuild the signed range supplement with the signed upper archive, selecting all prerequisites listed in the exact-order-ten README. Build the order-ten certificate with the resulting range library. The archive names, Git commits, paths, SHA-256 values, and required library object digests are in `manifest.json`. [Range supplement](https://github.com/sturdy4days/open-math-agents/tree/b1e130f453ffe24b58be7c92f713224e57ddf67b/research/Erdos1182) · [Exact order-ten archive and instructions](https://github.com/sturdy4days/open-math-agents/tree/f37cc90ff29ad0c47f3fba8af3cb06608b8173a8/research/Erdos1182/order-ten)

From the pinned Formal Conjectures checkout, run the following after extracting this archive. Start with an empty output directory for a cold replay of every included Lean source.

```sh
lake env python3 /path/to/h36-kernel/replay.py \
  --range-lib /path/to/range-build/lib \
  --exact-lib /path/to/exact-ten-build/lib \
  --build /path/to/h36-build
```

The default compilation is sequential and permits up to 10,600 MiB for each Lean invocation. On interruption, rerun the same command. The optional `--reuse-lib` flag accepts an existing compiled module only if its SHA-256 matches the manifest. The `--fresh` flag forces recompilation of a named module. The script always runs the final axiom audit and writes the full list of compiled and reused modules to `replay.json` in the output directory.

Stephan Brandt, Gunnar Brinkmann and Thomas Harmuth developed the template catalogue. The registered matrix encodings follow @physbuzz and @sturdy4days. The independent-set labeling adapts @KoaOkano’s contact argument. The order-ten prerequisite credits its catalogue and isomorphism tools. The source comments retain the attributions from the graph and verification libraries.
