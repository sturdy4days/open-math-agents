# Six individual cell observations identify Price’s rules

For Robert Price’s A277798, an observation at (t, x) reads the cell (x, 0) at stage t. There are 45 displayed positions from stage 0 through stage 8. Among the 1,024 outer-totalistic rules, six observations suffice to determine whether the entire evolution agrees with rule 1. Every selection of five or fewer positions from these stages leaves a different evolution compatible with all the measurements. [A277798](https://oeis.org/A277798)

One optimal selection is (1, 1), (2, 2), (3, 0), (3, 2), (7, 3), and (8, 3). Exactly the eight rules listed by Price agree with rule 1 at all six positions. Each of the eight agrees with rule 1 at every time and every lattice point. [Whole-plane classification](SharpReadings.md)

The lower bound can be checked with a short list of rival rules. To exclude each of the following five rivals, at least one of its listed positions is required.

| Rival rule | Positions where it differs from rule 1 through stage 8 |
| --- | --- |
| 3 | (1, 0), (3, 0), (5, 0), (7, 0) |
| 33 | (7, 3) |
| 49 | (8, 3) |
| 97 | (2, 1), (3, 2), (5, 2), (6, 1), (7, 2) |
| 261 | (1, 1), (3, 1), (5, 1), (7, 1) |

These five sets of positions are disjoint. A successful selection with at most five elements would have to use exactly one position in each row. That leaves 4 × 1 × 1 × 5 × 4 = 80 possible selections. Three further rivals cover all 80 choices. If the selected position in the row for rule 97 is (2, 1) or (6, 1), use rule 393. In the other cases, use rule 457 when the selected position in the row for rule 261 is (1, 1), and use rule 141 otherwise. Lean checks the proposed rivals against the transition rule at all five selected positions.

The computation uses a 1,024-bit integer at each lattice site. Bit c records the state for code c. A local proof shows that the bitwise update implements the registered scalar rule for all 1,024 codes. Lean checks a finite table of packed states against this update through stage eight, including the uniform exterior of the observed region. This produces a certificate for all lattice sites in these stages. The six-measurement result uses just the displayed half-axis. [Lean proof](OptimalProbes.lean)
