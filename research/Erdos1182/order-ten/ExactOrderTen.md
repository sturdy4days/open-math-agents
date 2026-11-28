# Exact order-ten values for Erdős 1182

Lean proves **F(10) = 18 and f(10) = 33** for the functions in the pinned Formal Conjectures statement. Every connected graph on ten vertices with at most 18 edges attains the Ramsey lower bound against a triangle. Among connected ten-vertex graphs that attain the bound, the maximum number of edges is 33. The explicit witness with graph6 code `ICXmt~~~w` has Ramsey threshold 19. Every triangle-free graph on 19 vertices contains this witness in its complement, and there are three extremal triangle-free hosts of order 18 up to the maximality and isomorphism conditions in the catalogue.

The proof certifies all 487 transitions from maximal triangle-free hosts of order 17 that avoid the witness. These yield three representatives of order 18. Extending those three proves the order-19 assertion. The new universal embedding certificate discharges the remaining condition in the earlier order-ten arithmetic reduction. The registered small-values problem also asks about other orders through 12. [Earlier arithmetic reduction](https://github.com/sturdy4days/open-math-agents/tree/b1e130f453ffe24b58be7c92f713224e57ddf67b/research/Erdos1182)

## Reproduce

Use Lean 4.33.1, Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. Rebuild the signed upper library and range supplement following the range supplement’s README, including its `--target Results` option. The replay driver verifies the fingerprint of the 15 imported objects. [Range supplement](https://raw.githubusercontent.com/sturdy4days/open-math-agents/b1e130f453ffe24b58be7c92f713224e57ddf67b/research/Erdos1182/erdos1182-range-supplement.tar.gz) · [Upper library](https://raw.githubusercontent.com/sturdy4days/open-math-agents/1a08bcf2ca9c68ffebb9cc7e1e1b8c7fa721cc15/research/Erdos1182/erdos1182-upper-sources.tar.gz)

Extract `exact-order-ten.tar.gz` and run the command below from the pinned Formal Conjectures Lake environment. Use Python 3.11 or later.

    lake env python3 /path/to/exact-order-ten/replay.py --prior-lib /path/to/range-build/lib --build /path/to/new-build

The archive contains the source closure of `FinalValues.lean`, the catalogue classification through order 18 and a fresh axiom audit. An empty build compiles every module. An interrupted build resumes from receipts. The optional `--reuse-dir DIR` accepts previously built objects with the manifest digest. The independent extracted replay records exactly which modules it recompiled or reused.

Brandt, Brinkmann and Harmuth published the graph table and developed the maximal triangle-free construction. Triangleramsey by Brinkmann, Goedgebeur and Schlage-Puchta, and nauty, supplied candidate labels and witnesses. Lean checks the finite catalogue, its exhaustiveness and the graph embeddings. The argument relating the verified catalogue to the arithmetic extrema uses contributions by earlier Left to Solve participants credited in the signed range and upper packages.
