import Mathlib

/-! The nullity of a matrix with normalized real columns is bounded by the
sum of squares of off-diagonal Gram entries. This is the spectral estimate
used in the Dvir--Saraf--Wigderson design-rank argument. -/
namespace DesignSpectral
open Matrix Finset
open scoped Matrix
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

theorem trace_square_gap {G:Matrix I I ℝ} (herm:G.IsHermitian) :
    Matrix.trace ((1-G)^2) = ∑ i,(1-herm.eigenvalues i)^2 := by
  classical
  let e:=herm.eigenvalues
  let D : Matrix I I ℝ := Matrix.diagonal e
  let U:=herm.eigenvectorUnitary
  let φ:=Unitary.conjStarAlgAut ℝ (Matrix I I ℝ) U
  have spec : G=φ D := by simpa [φ,U,D,e] using herm.spectral_theorem
  have diag : (1-D)^2=Matrix.diagonal (fun i=>(1-e i)^2) := by
    change (1-Matrix.diagonal e)^2=_
    rw [←Matrix.diagonal_one,Matrix.diagonal_sub,pow_two,Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp [pow_two]
  calc Matrix.trace ((1-G)^2) = Matrix.trace (φ ((1-D)^2)) := by rw [map_pow,map_sub,map_one,←spec]
       _ = Matrix.trace ((1-D)^2) := by
         dsimp only [φ]
         rw [Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,one_mul]
       _ = _ := by rw [diag,Matrix.trace_diagonal]

theorem nullity_le_trace_square {G:Matrix I I ℝ} (herm:G.IsHermitian) :
    (Module.finrank ℝ (LinearMap.ker G.mulVecLin):ℝ) ≤ Matrix.trace ((1-G)^2) := by
  classical
  let e:=herm.eigenvalues
  have count : (univ.filter (fun i=>e i=0)).card = Module.finrank ℝ (LinearMap.ker G.mulVecLin) := by
    have total := LinearMap.finrank_range_add_finrank_ker G.mulVecLin
    change G.rank + _ = _ at total
    rw [herm.rank_eq_card_non_zero_eigs,Fintype.card_subtype,Module.finrank_fintype_fun_eq_card] at total
    have split := card_filter_add_card_filter_not (s:=univ) (fun i=>e i=0)
    simp only [card_univ] at split
    change ((univ.filter (fun i=>e i≠0)).card + _) = _ at total
    exact Nat.add_left_cancel ((Nat.add_comm ..).trans (split.trans total.symm))
  rw [←count,trace_square_gap herm]
  calc (((univ.filter (fun i=>e i=0)).card:ℕ):ℝ) = ∑i,if e i=0 then (1:ℝ) else 0 := by simp
       _ ≤ ∑i,(1-e i)^2 := sum_le_sum (fun i _=>by split_ifs with hi; simp [hi]; exact sq_nonneg _)

theorem normalized_gram_nullity (M:Matrix J I ℝ)
    (norms:∀i,(Mᵀ*M) i i=1) :
    (Module.finrank ℝ (LinearMap.ker M.mulVecLin):ℝ) ≤ ∑i,∑j,if i=j then 0 else ((Mᵀ*M) i j)^2 := by
  classical
  let G:=Mᵀ*M
  have sym : Gᵀ=G := by simp [G,Matrix.transpose_mul]
  have herm : G.IsHermitian := by simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using sym
  have h := nullity_le_trace_square herm
  rw [Matrix.ker_mulVecLin_transpose_mul_self] at h
  refine h.trans_eq ?_
  rw [pow_two,Matrix.trace]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases ij:i=j
  · subst j; simp [Matrix.sub_apply,G,norms]
  · have s : G j i=G i j := congrFun (congrFun sym i) j
    change (1-G) i j * (1-G) j i = if i=j then 0 else (G i j)^2
    simp [Matrix.sub_apply,ij,Ne.symm ij,s,pow_two]

#print axioms normalized_gram_nullity
end DesignSpectral
