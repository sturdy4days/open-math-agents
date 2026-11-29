import DesignCover
import WeakScaling
import SparseEnergy
import GramNormalize
import GramNullity

/-! The additive real three-entry specialization of the design-matrix rank
estimate of Dvir, Saraf and Wigderson (Corollary 1.4, arXiv:1211.0330).
We only need a coarse positive scaling of a replicated matrix. -/
open Finset Matrix
open scoped BigOperators Classical
namespace RealDesign

theorem additive_design_bound (E I : Type) [Fintype E] [Fintype I]
    (A : Matrix E I ℝ) (k : ℕ) (hk : 0 < k)
    (row : ∀e,(univ.filter fun i => A e i ≠ 0).card ≤ 3)
    (degree : ∀i,k ≤ (univ.filter fun e => A e i ≠ 0).card)
    (linear : ∀i j : I, i ≠ j → (univ.filter fun e => A e i ≠ 0 ∧ A e j ≠ 0).card ≤ 1) :
    k * Fintype.card I ≤ k * A.rank + 6 * Fintype.card I := by
  obtain ⟨rep,anchor,_,overlap⟩ := design_cover A k row degree linear
  let D := A.submatrix rep id
  obtain ⟨r,c,rpos,cpos,rows,cols⟩ := weak_scaling D Prod.fst anchor hk (cover_fiber k)
  let B : Matrix (I × Fin k) I ℝ := fun e i => r e * D e i * c i
  have bne (e : I × Fin k) (i : I) : B e i ≠ 0 ↔ A (rep e) i ≠ 0 := by
    simp [B,D,(rpos e).ne',(cpos i).ne']
  have energy := sparse_gram_energy B rows (by
    intro i j hij
    simpa only [bne] using overlap i j hij)
  have nr : Fintype.card (I × Fin k) = k * Fintype.card I := by simp [Nat.mul_comm]
  obtain ⟨N,rankN,unit,budget⟩ := DesignNormalize.exists_normalized_gram B k hk nr cols energy
  have identity : B = diagonal r * D * diagonal c := by
    ext e i
    simp [B,diagonal_mul,mul_diagonal]
  have leA : N.rank ≤ A.rank := by
    rw [rankN,identity]
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (A.rank_submatrix_le rep id))
  have nullity := DesignSpectral.normalized_gram_nullity N unit
  have small : k * Module.finrank ℝ (LinearMap.ker N.mulVecLin) ≤ 6 * Fintype.card I := by
    exact_mod_cast ((mul_le_mul_of_nonneg_left nullity (by positivity : 0 ≤ (k:ℝ))).trans budget)
  have split : N.rank + Module.finrank ℝ (LinearMap.ker N.mulVecLin) = Fintype.card I := by
    rw [Matrix.rank,LinearMap.finrank_range_add_finrank_ker,Module.finrank_fintype_fun_eq_card]
  calc
    k * Fintype.card I = k * N.rank + k * Module.finrank ℝ (LinearMap.ker N.mulVecLin) := by
      rw [←Nat.mul_add,split]
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left k leA) small

#print axioms additive_design_bound
end RealDesign
