# Both registered extremal values at order eleven

In the notation of Erdős problem 1182, **F(11)=23 and f(11)=41**. Every connected graph on eleven vertices with at most 23 edges is triangle-good, and some connected graph with 24 edges is not. The largest triangle-good graph on eleven vertices has 41 edges. Brandt, Brinkmann and Harmuth's 1998 table gives the same values. [Original article](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v5i1r7)

The two registered 41-edge templates have missing-edge matrix masks `158495020111019088292975255562` and `9444734656926049394710`. Every triangle-free red coloring on 21 vertices contains each in blue. A red K₁₀,₁₀ on 20 vertices avoids them both because each is connected. Thus each graph has triangle Ramsey number exactly 21. [First template, verifier and induction proof](https://github.com/sturdy4days/open-math-agents/blob/40b9cf74ac63de71fd1d0aa3bcf30885805c8914/research/Erdos1182/exact-order-eleven-maximum/ExactMaximumEleven.md)

The signed Lean sparse-cover theorem embeds every connected eleven-vertex graph with at most 23 edges in one of the two templates. Consequently its blue embedding also exists on 21 vertices, and K₁₀,₁₀ gives the corresponding lower Ramsey bound. This proves F(11)≥23. The registered 24-edge counterexample gives F(11)≤23. Either 41-edge template supplies f(11)≥41, and the independently kernel-checked eight-host upper obstruction gives f(11)≤41. [Sparse-cover theorem](https://github.com/sturdy4days/open-math-agents/blob/db9730f8b55193b6414ac50ec2a200364b0689f2/research/Erdos1182/all-sparse-orders/SparseAllOrdersH1.md) · [Checked upper bounds](https://github.com/sturdy4days/open-math-agents/tree/1a08bcf2ca9c68ffebb9cc7e1e1b8c7fa721cc15/research/Erdos1182)

| Registered template | Parent graphs, all levels | Verified isomorphisms | Verified blue placements | Last parent level | Blue placements on 21 |
| --- | ---: | ---: | ---: | ---: | ---: |
| First | 67,190 | 192,868 | 1,464,589 | 127 | 6,216 |
| Second | 87,106 | 284,396 | 3,149,645 | 57 | 6,374 |

Each 21-vertex inventory is empty. The finite maximal-extension certificates were replayed with a standalone C++17 checker. A complete Lean kernel replay of those finite host certificates remains open. The separate sparse cover, upper bounds and abstract priority-extension reduction have Lean proofs.

## Replay of the second template

Keep the four `second-*.zip` bundles beside `replay.py`, `replay.cpp` and `second-manifest.json`. Run `python3 replay.py second` with Python 3 and a C++17 compiler. The script checks every archive digest, the target encoding, its 41 edges and its connectedness. It extracts the dataset into a fresh temporary directory, recompiles the verifier and checks the full output against the per-level manifest. The procedure runs offline.

For each maximal parent P, an extension chooses a set S of old vertices. It removes edges inside S and adds a new vertex adjacent exactly to S. The independent checker reconstructs each stated blue map or isomorphism from its binary representation, verifies it edge by edge, and independently enumerates which S can occur for a priority root. Its coverage proof includes twin deletion, saturation-preserving deletion and minimum-degree deletion when neither earlier case applies. The first-template note gives the proof of that trichotomy and the empty-to-full-order induction. [Extension argument](https://github.com/sturdy4days/open-math-agents/blob/40b9cf74ac63de71fd1d0aa3bcf30885805c8914/research/Erdos1182/exact-order-eleven-maximum/ExactMaximumEleven.md)
