import DesignBound
import GramTrace

/-! The multiplicative three-entry, pair-overlap-one specialization of
Dvir–Saraf–Wigderson's design-matrix rank estimate (Corollary 1.4). -/
open Finset Matrix
open scoped BigOperators Classical
namespace RealDesign

theorem multiplicative_design_bound (E I : Type) [Fintype E] [Fintype I]
    (A : Matrix E I ℝ) (k : ℕ)
    (row : ∀e,(univ.filter fun i => A e i ≠ 0).card ≤ 3)
    (degree : ∀i,k ≤ (univ.filter fun e => A e i ≠ 0).card)
    (linear : ∀i j : I, i ≠ j → (univ.filter fun e => A e i ≠ 0 ∧ A e j ≠ 0).card ≤ 1) :
    k * Fintype.card I ≤ (k+6)*A.rank := by
  by_cases hk0:k=0
  · simp [hk0]
  have hk:0<k := Nat.pos_of_ne_zero hk0
  by_cases hn0:Fintype.card I=0
  · simp [hn0]
  have hn : (0:ℝ)<Fintype.card I := by exact_mod_cast Nat.pos_of_ne_zero hn0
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
  let d := ∑i,∑j,if i=j then (0:ℝ) else ((Nᵀ*N) i j)^2
  have tr : (Fintype.card I:ℝ)^2 ≤ (N.rank:ℝ)*((Fintype.card I:ℝ)+d) :=
    DesignSpectral.normalized_rank_trace N unit
  change (k:ℝ)*d ≤ 6*(Fintype.card I:ℝ) at budget
  have u := mul_le_mul_of_nonneg_left tr (show 0≤(k:ℝ) by positivity)
  have v := mul_le_mul_of_nonneg_left budget (show 0≤(N.rank:ℝ) by positivity)
  have cap : (k:ℝ)*(Fintype.card I:ℝ)*(Fintype.card I:ℝ) ≤
      (((k:ℝ)+6)*(N.rank:ℝ))*(Fintype.card I:ℝ) := by nlinarith only [u,v]
  have reduced := (mul_le_mul_iff_left₀ hn).mp cap
  have natBound : k*Fintype.card I≤(k+6)*N.rank := by exact_mod_cast reduced
  exact natBound.trans (Nat.mul_le_mul_left _ leA)

#print axioms multiplicative_design_bound
end RealDesign
