import Mathlib

/-!
# Positive hyperbolicity thresholds of the partition Jensen polynomials

OEIS A324794 lists six conjectured thresholds, for degrees 1, 2, 4, 8, 16 and 32.
The coefficients use the ordinary partition numbers. A threshold is the least
positive shift from which every subsequent polynomial has only real zeros.
This positive-index convention gives the entry's value 1 in degree 1.

Sources: https://oeis.org/A324794, https://arxiv.org/abs/1902.07321,
https://arxiv.org/abs/1904.12727 (including a proof of the degree-4 threshold).
-/

namespace OMA.S_oeis_a324794

open Polynomial

/-- The Jensen polynomial of degree `d` and shift `m` for the partition function. -/
noncomputable def partitionJensen (d m : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (d + 1),
    C ((d.choose j * Nat.card (Nat.Partition (m + j)) : ℕ) : ℝ) * X ^ j

/-- Every complex zero is real, allowing repeated roots. -/
def IsHyperbolic (p : ℝ[X]) : Prop :=
  ∀ z : ℂ, p.eval₂ (algebraMap ℝ ℂ) z = 0 → z.im = 0

/-- The six entries in the OEIS data, starting at index zero. -/
def reportedThreshold : Fin 6 → ℕ := ![1, 25, 206, 1269, 6917, 35627]

theorem main : ∀ i : Fin 6,
    IsLeast {N : ℕ | 0 < N ∧ ∀ m : ℕ, N ≤ m → IsHyperbolic (partitionJensen (2 ^ i.val) m)}
      (reportedThreshold i) := by
  sorry

end OMA.S_oeis_a324794
