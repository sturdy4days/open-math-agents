# Two adjacent blocks determine a universal Roth digit code

Let R(n) be the greatest size of a subset of n consecutive integers containing no nonconstant three-term arithmetic progression. A two-phase code of radix b has digit alphabets D and E in {0,…,b−1}. For a progression-free set of input indices, replace each occupied index i by the translated block bi+D or bi+E according to its parity. The two phases can be interchanged.

**A code preserves every progression-free input exactly when D∪(b+E) and E∪(b+D) are both progression-free.** The two finite tests are necessary because {0,1} is a valid input. To see sufficiency, take a progression of outputs with parent indices i,j,k. The bounded digits imply i+k−2j is either zero or ±1. If it is zero, the input condition forces all three points into one block. Otherwise the endpoints have opposite parity. Their low digits, together with the middle digit, yield a forbidden progression in one of the two adjacent-block tests.

Write C(b) for the maximum total |D|+|E| among universal codes of radix b. It can decrease when the radix increases.

| Radix | C(b) | Least final-block width attaining C(b) | Universal bound for every n |
|---|---:|---:|---|
| 23 | 14 | 16 | 7R(n) ≤ R(23(n−1)+16) |
| 24 | 13 | 13 | 13R(n) ≤ 2R(24(n−1)+13) |

At radix 23, use D={0,4,6,9,10,13,15} and E={0,2,5,6,9,11,15}. At radix 24, use D={0,2,3,8,9,11,12} and E={1,3,4,8,10,11}. Packing the same maximizing input with the two opposite orientations and adding the two cardinalities gives the displayed inequalities. The Lean source also proves explicit inequalities at radices 13, 17, 18, 20 and 22, including 6R(n) ≤ R(20(n−1)+12).

For all positive c, **C(cb) ≤ c C(b)**. Split both digit alphabets by residue modulo c and rescale each residue class. An ordinary progression in either rescaled adjacent test would lift to one in the original test, so every class gives a valid radix-b code. Summing its total size over the c classes proves the inequality. In particular a radix divisible by 24 has C(24c) ≤ 13c.

The alternating-alphabet construction and the examples at radices 6 and 15 were given by hrishikeshio in Left to Solve desk notes 174991 and 175073. Deldor14’s periodic-substitution framework covers more general encodings. [Event desk](https://lefttosolve.com/p/Erdos142.erdos_142.variants.three) · [Periodic substitutions](https://github.com/Deldor14/open-math-agents/blob/f9e69470cc16a32b723de9068501b8f01ef5c580/research/erdos142-parity/scalar-barriers/PeriodicSubstitution.md)

## Verification

The pinned Lean 4.33.1 kernel checked the adjacent-block equivalence, the residue-class bound, the cardinality argument and the seven explicit Roth inequalities. The standalone source compiled without diagnostics, and eleven audited declarations use only `propext`, `Classical.choice` and `Quot.sound`. [Lean source](TwoPhase.lean)

The four finite upper bounds were verified by a separate, deterministic SAT calculation. There is one Boolean variable for each allowed digit in each phase. In each orientation, forbid every ordinary three-term progression by a three-literal clause. A sequential cardinality counter requires at least the proposed digit total. Its one-directional clauses suffice because a true counter at position (i,j) implies at least j of the first i inputs are true. Conversely any selection meeting the target extends to a satisfying counter assignment by its actual prefix counts. Thus unsatisfiability excludes exactly the proposed size and larger sizes.

CaDiCaL 2.1.2 returned textual LRAT refutations. A separate C++ verifier replayed each ordered reverse-unit-propagation step and checked derivation of the empty clause. It rejects RAT steps. The two full-radix exclusions needed 77,793 and 261,381 verified steps, respectively. Widths 15 at radix 23 and 12 at radix 24 needed 810 and 190 steps. A second, independent exhaustive search enumerating the two low alphabets agreed on all four bounds. The large proof traces can be regenerated locally. Their hashes and the input hashes are recorded in the certificate manifest. [Manifest](certificates.json) · [SAT encoder](capacity_cnf.py) · [Independent verifier](verify_lrat.cpp)

With CaDiCaL 2.1.2, Python 3 and a C++20 compiler, run the following in the directory containing these research files.

```sh
sh certify.sh 23 23 15 /tmp/roth-base23
sh certify.sh 24 24 14 /tmp/roth-base24
sh certify.sh 23 15 14 /tmp/roth-width15
sh certify.sh 24 12 13 /tmp/roth-width12
```

These results concern finite digit templates and inequalities for the genuine Roth number. The asymptotic equivalent asked for in Erdős problem 142 remains open.
