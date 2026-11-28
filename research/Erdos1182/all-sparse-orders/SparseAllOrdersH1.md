# All four sparse placements for Erdős problem 1182

`SparsePlacement.full_sparse_requirement` proves the exact `H1` declaration of the merged small-values reduction R2. It applies to each of the four graph orders 9, 10, 11 and 12, with their corresponding edge counts and candidate matrices. The proof uses the previously checked order-nine reduction and order-ten theorem together with the new order-eleven and order-twelve finite classifications.

`SparsePlacement.exact_sparse_H2` also proves the exact joint order-eleven and order-twelve clause in R2.H1.R1. Both endpoints are in `ExactSparseH2.lean` and use only `propext`, `Classical.choice` and `Quot.sound`.

The merged parent is `Submission.lean`, SHA-256 `a39b5a5695c95f51d95605e13c3079e323a015e65f3b8c226f05f2a9b58dc745`. The adjacent aliases import the original locally replayed parent files under their OMA module paths. The archive includes every local mathematical source and retains the original attribution. Stephan Brandt, Gunnar Brinkmann and Thomas Harmuth computed the templates. The OMA matrix encodings follow @physbuzz and @sturdy4days.

## Replay

Use Lean 4.33.1, mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Build its `FormalConjectures.ErdosProblems.«1182»` module. Extract this source archive into an empty directory, then run `lake env python /path/to/extracted/replay.py` from the pinned Formal Conjectures project.

The manifest records every source checksum. The verification reports give the parent sources, objects, individual finite checks, axiom audits and final compilation. The original sources and module aliases for the previously audited parents reproduce their upstream style warnings. The new classified census and both final endpoints replay without warnings.
