# A 38-edge graph with triangle Ramsey number 23

The connected twelve-vertex graph with missing-edge matrix `2722923792813746204010992452809337130038` has 38 edges and triangle Ramsey number 23. The proof gives `38 ≤ Erdos1182.f 12`. Together with the eleven-vertex witness and triangle attachment it proves `3*n/2 + 20 ≤ Erdos1182.f n` for every `n ≥ 11`, using natural-number division. The theorem names are `H38Value.exact_ramsey`, `H38Value.density`, and `H38Value.growth`.

In a red-triangle-free host on 23 vertices, the previously certified 36-edge graph appears in blue on eleven vertices. Among the twelve remaining vertices, three disjoint red edges complete the new target, a red-independent ten-set forces the target through a five-leaf star, or the exterior itself contains the target in blue. Three Lean-checked refutations discharge these cases. Their source clause counts and reverse unit propagation counts appear in the manifest. The sorted three-pair certificate alone has 4,481 source clauses and 18,479 deductions with 350,272 positive hints.

## Replay

Use Lean 4.33.1, Python 3.11 or newer, and Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. Build `FormalConjectures.ErdosProblems.«1182»` in that checkout. Build the signed H36 archive with its range and exact-order-ten prerequisites. Its README provides the build commands, and this manifest records all four signed prerequisite archives and their SHA-256 checksums. [H36 source archive and README](https://github.com/sturdy4days/open-math-agents/tree/33c652eabcbb7f26b8d54528cb050c806c05b5d0/research/Erdos1182/kernel-eleven-lower-36)

Extract this archive, enter the pinned Formal Conjectures checkout, and run the following. A new build directory and no reuse options give a cold compilation of every included Lean source.

```sh
lake env python3 /path/to/h38-kernel/replay.py \
  --formal-conjectures . \
  --range-lib /path/to/range-build/lib \
  --exact-lib /path/to/exact-ten-build/lib \
  --h36-lib /path/to/h36-build/lib \
  --build /path/to/h38-build
```

The default per-process Lean memory cap is 11,500 MiB. The script checks the two Git revisions, the source of the Erdős 1182 article, all 195 H36 prerequisite object hashes, the range fingerprint components and the signed order-ten endpoint object. It then compiles the new sources in dependency order. An interrupted build can resume with the same command. An optional `--reuse-lib` directory supplies objects only when their hashes match the manifest. Use `--fresh MODULE` to rebuild a particular module even if a matching object exists. The final audit runs on every invocation and reports the axioms of the public graph, certificate and arithmetic theorems. Outputs are recorded in the chosen build directory.

The template encodings follow the work of Stephan Brandt, Gunnar Brinkmann and Thomas Harmuth and the OMA encodings of @physbuzz and @sturdy4days. The independent-set argument reuses @KoaOkano’s high-degree method through the previously verified `BridgeHigh` source. The included source matches that signed version byte for byte. [Clique-bridge source](https://github.com/sturdy4days/open-math-agents/tree/2012cc5d158d7f27e78d833478161426ba4d214b/research/Erdos1182/clique-bridge)
