import Mathlib

/-! The off-diagonal Gram energy of a matrix with normalized rows and
at most three shared rows between any two columns. -/
open Finset
open scoped BigOperators
namespace RealDesign

variable {E I : Type*} [Fintype E] [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem column_pair_energy (B : Matrix E I ℝ) (i j : I)
    (few : (univ.filter (fun r => B r i ≠ 0 ∧ B r j ≠ 0)).card ≤ 3) :
    (∑ r, B r i * B r j)^2 ≤ 3 * ∑ r, (B r i)^2 * (B r j)^2 := by
  classical
  let S := univ.filter (fun r => B r i ≠ 0 ∧ B r j ≠ 0)
  let f := fun r => B r i * B r j
  have vanishes (r : E) (outside : r ∉ S) : f r = 0 := by
    by_cases h : B r i = 0
    · simp [f, h]
    · have h' : B r j = 0 := by
        by_contra hn
        exact outside (by simp [S,h,hn])
      simp [f,h']
  have restrict : ∑ r ∈ S, f r = ∑ r, f r :=
    sum_subset (subset_univ _) fun r _ hi => vanishes r hi
  have squares : ∑ r ∈ S, (f r)^2 = ∑ r, (B r i)^2 * (B r j)^2 := by
    rw [sum_subset (subset_univ S) (fun r _ hi => by simp [vanishes r hi])]
    simp only [f,mul_pow]
  have count : (S.card : ℝ) ≤ 3 := by exact_mod_cast few
  change (∑ r, f r)^2 ≤ _
  rw [← restrict, ← squares]
  exact (sq_sum_le_card_mul_sum_sq (s:=S) (f:=f)).trans
    (mul_le_mul_of_nonneg_right count (sum_nonneg fun r _ => sq_nonneg _))

theorem sparse_gram_energy (B : Matrix E I ℝ)
    (norm : ∀r, ∑ i, (B r i)^2 = 1)
    (overlap : ∀i j : I, i ≠ j →
      (univ.filter (fun r => B r i ≠ 0 ∧ B r j ≠ 0)).card ≤ 3) :
    (∑ i, ∑ j ∈ univ.erase i, (∑ r, B r i * B r j)^2) ≤ 3 * (Fintype.card E : ℝ) := by
  classical
  have row (r : E) : ∑ i, ∑ j, (B r i)^2 * (B r j)^2 = 1 := by
    simp_rw [← mul_sum, norm, mul_one]
    exact norm r
  calc
    _ ≤ ∑ i, ∑ j ∈ univ.erase i, 3 * ∑ r, (B r i)^2 * (B r j)^2 := by
      exact sum_le_sum fun i _ => sum_le_sum fun j hj =>
        column_pair_energy B i j (overlap i j (ne_of_mem_erase hj).symm)
    _ ≤ ∑ i, ∑ j, 3 * ∑ r, (B r i)^2 * (B r j)^2 := by
      exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (erase_subset i univ)
        (fun j _ _ => by positivity)
    _ = 3 * ∑ r, ∑ i, ∑ j, (B r i)^2 * (B r j)^2 := by
      conv_lhs => simp only [← mul_sum]
      apply congrArg (fun a : ℝ => 3 * a)
      calc
        _ = ∑ i, ∑ r, ∑ j, (B r i)^2 * (B r j)^2 := sum_congr rfl fun i _ => sum_comm
        _ = _ := sum_comm
    _ = _ := by simp [row]

#print axioms sparse_gram_energy
end RealDesign
