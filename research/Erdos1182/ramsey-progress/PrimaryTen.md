# The primary ten-vertex Ramsey certificate reduces to 43 induced roots

Let P be the ten-vertex graph with registered missing-edge mask 618970019714747783169716278. Lean proves that any triangle-free graph on 19 vertices avoiding P in its complement extends to a maximal triangle-free graph with one of 43 explicitly listed induced red roots. The same proof supplies a Boolean model of the rooted graph constraints. Ruling out those 43 models suffices for the registered Ramsey certificate. Brandt, Brinkmann and Harmuth published the underlying graph table in 1998. @physbuzz supplied the registered mask reduction and @KoaOkano proved the high-degree cases. [Original table](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v5i1r7) · [Mask reduction, #8048](https://github.com/lefttosolve2/open-math-agents/pull/8048) · [High-degree cases, #13543](https://github.com/lefttosolve2/open-math-agents/pull/13543)

The signed predecessor puts a blue copy of the secondary ten-vertex graph in every such 19-vertex host. Its twelve missing edges allow 4,096 internal colorings. Of these, 896 contain a red triangle and 3,020 already contain P in blue. The other 180 are isomorphic to one of 50 explicitly given roots. Lean checks a triangle, graph injection, or isomorphism for every coloring. It independently proves the equality between the registered square mask and the triangular encoding used for computation. [Signed order-ten certificate](https://github.com/sturdy4days/open-math-agents/blob/f37cc90ff29ad0c47f3fba8af3cb06608b8173a8/research/Erdos1182/order-ten/ExactOrderTen.md)

Seven of the 50 representatives have kernel-verified exclusions in this snapshot.

| Index among 50 | Induced red mask in triangular order | Verified exclusion |
| ---: | ---: | --- |
| 5 | 5374997 | Any maximal triangle-free host, including infinite hosts |
| 7 | 1180721 | Maximal triangle-free host on 19 vertices |
| 9 | 1180785 | Maximal triangle-free host on 19 vertices |
| 15 | 1181268 | Maximal triangle-free host on 19 vertices |
| 16 | 1181269 | Maximal triangle-free host on 19 vertices |
| 21 | 5375572 | Maximal triangle-free host on 19 vertices |
| 27 | 5375584 | Maximal triangle-free host on 19 vertices |

For representative 5, anchored vertices 1 and 4 are nonadjacent and have no common neighbor inside the root. Maximality supplies an outside common neighbor. Its neighbors inside the root form an independent set containing both anchors. Exactly twelve profiles remain, and each gives an explicit blue copy of P.

For each of the six other representatives, the proof extends the anchor labeling to the outside vertices by sorting their red incidences to the anchors. The Boolean clauses express the exact root, triangle-freeness, common red neighbors for nonedges, sorted profiles, and explicit candidate copies of P. A separate Lean proof shows every used clause follows from those graph conditions. Reverse unit propagation then refutes the clauses. Every checked theorem in the packet uses only the standard Lean axioms reported by the replay.

## Replay

Use Python 3.11 or newer and the Lean 4.33.1 Formal Conjectures environment pinned by the predecessor. First replay the signed order-ten archive as instructed there. Then extract this source archive and run the command below from the same Lake environment. Keep the predecessor's prior-library paths in LEAN_PATH.

    lake env python3 /path/to/primary-ten-rooted/replay.py --ten-archive /path/to/exact-order-ten.tar.gz --ten-lib /path/to/order-ten-build/lib --build /path/to/new-rooted-build

The verifier checks the SHA-256 of the signed predecessor archive, its direct imported proof objects, and each supplement source. An empty build checks every supplement module. The optional repeatable argument `--reuse-lib DIR` accepts only objects with a recorded SHA-256. Use `--fresh MODULE` to force selected modules to rebuild. The replay records each compiled or reused module separately. `PrimaryTable.lean` contains the registered certificate implication, and `roots.csv` lists every representative and its status in this snapshot.
