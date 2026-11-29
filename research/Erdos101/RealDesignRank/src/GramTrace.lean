import GramNullity

/-! The squared trace of a normalized Gram matrix bounds the rank from below
by Cauchy–Schwarz on its nonzero eigenvalues. -/
namespace DesignSpectral
open Matrix Finset
open scoped Matrix BigOperators Classical
variable {I J : Type*} [Fintype I] [Fintype J]

theorem sum_sq_le_card_support (x:I→ℝ) :
    (∑i,x i)^2≤((univ.filter fun i=>x i≠0).card:ℝ)*(∑i,(x i)^2) := by
  let S := univ.filter fun i=>x i≠0
  have su : ∑i∈S,x i = ∑i,x i := sum_subset (filter_subset ..) (by
    intro i _ hi
    by_contra h
    exact hi (mem_filter.mpr ⟨mem_univ _, h⟩))
  have su2 : ∑i∈S,(x i)^2 = ∑i,(x i)^2 := sum_subset (filter_subset ..) (by
    intro i _ hi
    have zero : x i=0 := by
      by_contra h
      exact hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    simp [zero])
  have cs : (∑i∈S,x i)^2 ≤ (S.card:ℝ)*(∑i∈S,(x i)^2) := sq_sum_le_card_mul_sum_sq
  rwa [su,su2] at cs

theorem trace_sq_le_rank_trace_square {G:Matrix I I ℝ} (herm:G.IsHermitian) :
    G.trace^2 ≤ (G.rank:ℝ) * ((G^2).trace) := by
  let e:=herm.eigenvalues
  let D:=diagonal e
  let U:=herm.eigenvectorUnitary
  let φ:=Unitary.conjStarAlgAut ℝ (Matrix I I ℝ) U
  have spec : G=φ D := by simpa [φ,U,D,e] using herm.spectral_theorem
  have sums : (G^2).trace = ∑i,(e i)^2 := by
    calc (G^2).trace = (φ (D^2)).trace := by rw [map_pow,←spec]
         _ = (D^2).trace := by
           dsimp only [φ]
           rw [Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,one_mul]
         _ = _ := by
           dsimp only [D]
           rw [pow_two,diagonal_mul_diagonal,trace_diagonal]
           simp [pow_two]
  have count : G.rank = (univ.filter fun i=>e i≠0).card := by
    rw [herm.rank_eq_card_non_zero_eigs,Fintype.card_subtype]
  have tr : G.trace=∑i,e i := by simpa [e] using herm.trace_eq_sum_eigenvalues
  rw [count,tr,sums]
  exact sum_sq_le_card_support e

theorem normalized_rank_trace (M:Matrix J I ℝ) (unit:∀i,(Mᵀ*M) i i=1) :
    (Fintype.card I:ℝ)^2 ≤ (M.rank:ℝ)*((Fintype.card I:ℝ)+
      ∑i,∑j,if i=j then 0 else ((Mᵀ*M) i j)^2) := by
  let G:=Mᵀ*M
  have symmG : Gᵀ=G := by simp [G,transpose_mul]
  have herm : G.IsHermitian := by
    simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using symmG
  have tr : G.trace = Fintype.card I := by
    simp only [Matrix.trace,Matrix.diag,G,unit,sum_const,card_univ,nsmul_eq_mul,mul_one]
  have tr2 : (G^2).trace = (Fintype.card I:ℝ)+∑i,∑j,if i=j then 0 else (G i j)^2 := by
    have parts (i:I) : (G*G) i i = 1+∑j,if i=j then 0 else (G i j)^2 := by
      rw [mul_apply]
      calc (∑j,G i j*G j i) =
          ∑j,((if i=j then (1:ℝ) else 0)+(if i=j then 0 else (G i j)^2)) := by
            apply sum_congr rfl
            intro j _
            by_cases ij:i=j
            · subst j
              simp [G,unit]
            · have s : G j i=G i j := congrFun (congrFun symmG i) j
              simp [ij,s,pow_two]
           _ = _ := by rw [sum_add_distrib]; simp
    rw [Matrix.trace,pow_two]
    change (∑i,(G*G) i i) = _
    simp_rw [parts]
    simp [sum_add_distrib]
  have gr : G.rank=M.rank := rank_transpose_mul_self M
  have h := trace_sq_le_rank_trace_square herm
  rw [tr2,tr,gr] at h
  exact h

#print axioms normalized_rank_trace
end DesignSpectral
