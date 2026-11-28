# Four induced-root exclusions for the first order-eleven template

Let H be the graph with row-major missing-edge mask 158495020111019088292975255562. If a maximal triangle-free graph R on 21 vertices has an induced ten-vertex subgraph with one of the following *red-edge* triangular codes, R's blue complement contains H. The edge ij of a ten-vertex root at i<j has bit j(j−1)/2+i.

| Root index in the published anchor table | Red-edge code | Retained input clauses | Unit-propagation deductions |
| --- | --- | --- | --- |
| 8 | 51 | 5,364 | 14,597 |
| 18 | 598 | 4,019 | 7,240 |
| 24 | 9,796 | 5,824 | 13,408 |
| 48 | 140,868 | 4,168 | 4,354 |

To replay the four finite proofs, extract `FirstRootCertificates.tar.gz` and run `python3 verify_roots.py` inside the extracted directory. It checks the origin of every retained input, every unit inference, and the final empty clause directly with the Python standard library.

Fix the root labeling and order the other 11 vertices lexicographically by their red incidence vectors to the root. The initial clauses have five graph-theoretic origins.

- Each red edge or nonedge of the ten-vertex root has its specified truth value.
- Three red edges cannot form a triangle.
- If a pair is blue, some third vertex is a common red neighbor. This is the maximality assumption. Auxiliary variables name possible common neighbors.
- Prefix variables propagate agreement between successive exterior incidence vectors. At the first unequal root position the previous vector has 0 and the next has 1.
- Each proposed injection of H into the twenty-one host vertices must hit a red edge if the blue graph avoids H. The checker constructs every such clause directly from the original row-major matrix. A fixed blue root edge cannot serve as a hit.

To certify a derived clause, assume its negation. Each listed prior clause is unit under that assumption and the earlier forced assignments until the final prior clause is false. This verifies the derived clause by contradiction. Rejecting at any point stops the replay.

The published ten-vertex root reduction gives 176 possible codes for an order-21 counterexample, so these four exclusions are partial progress on the registered host certificate. The general conversion of a maximal red graph into this ordered clause system has already been checked in Lean. [Published root and graph clauses](https://github.com/sturdy4days/open-math-agents/tree/0ef99484d878612142c1b5163efe49d5308f3a9f/research/Erdos1182/ramsey-progress)
