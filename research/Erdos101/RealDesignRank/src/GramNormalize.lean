import Mathlib

/-!
# Normalizing a scaled, replicated design matrix

A lower bound for every squared column norm sends the raw off-diagonal
Gram energy to a bound for the unit-column normalization. All rank
comparisons below are over the real numbers.
-/

namespace DesignNormalize
open Matrix Finset
open scoped Matrix Classical

theorem scale_rank {E I : Type*} [Fintype E] [Fintype I] (A : Matrix E I ℝ)
    (a : E → ℝ) (b : I → ℝ) (ha : ∀ r, a r ≠ 0) (hb : ∀ i, b i ≠ 0) :
    (diagonal a * A * diagonal b).rank = A.rank := by
  have db : (diagonal b).det ≠ 0 := by
    rw [det_diagonal]
    exact prod_ne_zero_iff.mpr fun i _ => hb i
  rw [rank_mul_eq_left_of_det_ne_zero _ _ db]
  apply rank_mul_eq_right_of_det_ne_zero
  rw [det_diagonal]
  exact prod_ne_zero_iff.mpr fun r _ => ha r

theorem scaled_replicated_rank_le {R E I : Type*} [Fintype R] [Fintype E] [Fintype I]
    (A : Matrix R I ℝ) (row : E → R) (a : E → ℝ) (b : I → ℝ) :
    (diagonal a * (A.submatrix row id) * diagonal b).rank ≤ A.rank :=
  (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (A.rank_submatrix_le row id))

theorem exists_normalized_gram {E I : Type*} [Fintype E] [Fintype I]
    (B : Matrix E I ℝ) (k : ℕ) (positive : 0 < k) (size : Fintype.card E = k*Fintype.card I)
    (norms : ∀ i, 3*(k:ℝ)/4 ≤ ∑ r, (B r i)^2)
    (energy : (∑ i, ∑ j ∈ univ.erase i, (∑ r, B r i*B r j)^2) ≤ 3*(Fintype.card E:ℝ)) :
    ∃ N : Matrix E I ℝ, N.rank = B.rank ∧ (∀ i, (Nᵀ * N) i i = 1) ∧
      (k:ℝ)*(∑ i, ∑ j, if i=j then 0 else ((Nᵀ * N) i j)^2) ≤ 6*(Fintype.card I:ℝ) := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast positive
  let d (i : I) := ∑ r, (B r i)^2
  let q (i : I) := Real.sqrt (d i)
  have dp (i : I) : 0 < d i := (by positivity : 0 < 3*(k:ℝ)/4).trans_le (norms i)
  have qp (i : I) : 0 < q i := Real.sqrt_pos.mpr (dp i)
  have qs (i : I) : q i ^ 2 = d i := Real.sq_sqrt (dp i).le
  let N := B * diagonal (fun i => (q i)⁻¹)
  have rank : N.rank = B.rank := by
    apply rank_mul_eq_left_of_det_ne_zero
    rw [det_diagonal]
    exact prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (qp i).ne'
  let G := Nᵀ*N
  have product (i j : I) :
      G i j * (q i*q j) = ∑ r, B r i*B r j := by
    dsimp only [G]
    rw [mul_apply,Finset.sum_mul]
    simp only [transpose_apply,N,mul_diagonal]
    apply sum_congr rfl
    intro r _
    field_simp [(qp i).ne',(qp j).ne']
  have one (i : I) : G i i = 1 := by
    have h := product i i
    have eq : (∑ r, B r i * B r i) = d i := by simp [d,pow_two]
    rw [←sq,qs,eq] at h
    exact (mul_right_cancel₀ (dp i).ne' (h.trans (one_mul _).symm))
  have bound (i j : I) :
      (9*(k:ℝ)^2)*(G i j)^2 ≤ 16*(∑ r, B r i*B r j)^2 := by
    have dd := mul_le_mul (norms i) (norms j)
      (by positivity : 0 ≤ 3*(k:ℝ)/4) (dp i).le
    have d2 : 9*(k:ℝ)^2 ≤ 16*(d i*d j) := by dsimp only [d]; linarith only [dd]
    rw [←product, mul_pow, mul_pow, qs, qs]
    calc
      _ ≤ (16*(d i*d j))*(G i j)^2 := mul_le_mul_of_nonneg_right d2 (sq_nonneg _)
      _ = _ := by ring
  let total := ∑ i, ∑ j ∈ univ.erase i, (G i j)^2
  have sumBound : 9*(k:ℝ)^2*total ≤ 16* (3*(Fintype.card E:ℝ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left energy (by norm_num : (0:ℝ)≤16))
    dsimp only [total]
    simp only [Finset.mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => bound i j
  have totalEq : (∑ i, ∑ j, if i=j then 0 else (G i j)^2) = total := by
    apply sum_congr rfl
    intro i _
    rw [← sum_erase_add _ _ (mem_univ i)]
    simp only [if_true,add_zero]
    apply sum_congr rfl
    intro j hm
    exact if_neg (ne_of_mem_erase hm).symm
  have se : (Fintype.card E:ℝ) = (k:ℝ)*(Fintype.card I:ℝ) := by exact_mod_cast size
  refine ⟨N,rank,one,?_⟩
  change (k:ℝ)*(∑ i, ∑ j, if i=j then 0 else (G i j)^2) ≤ _
  rw [totalEq]
  rw [se] at sumBound
  apply le_of_mul_le_mul_left (a := 9*(k:ℝ)) _ (by positivity)
  have countNonnegative : (0:ℝ) ≤ Fintype.card I := by positivity
  nlinarith only [sumBound,mul_nonneg hk.le countNonnegative]

#print axioms scale_rank
#print axioms scaled_replicated_rank_le
#print axioms exists_normalized_gram
end DesignNormalize
