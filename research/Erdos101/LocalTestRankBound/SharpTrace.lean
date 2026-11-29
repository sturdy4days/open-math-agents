import GramTrace

/-! A Gram trace estimate with uniform lower bounds on nearly balanced columns. -/
namespace SharpDesign
open Finset Matrix
open scoped Matrix BigOperators Classical

theorem approximate_trace_bound {E I : Type*} [Fintype E] [Fintype I]
    (B:Matrix E I ℝ) (k ε:ℝ) (εpos:0≤ε)
    (rows:∀ r,∑i,(B r i)^2=1)
    (cols:∀i,k-ε≤∑r,(B r i)^2)
    (size:(Fintype.card E:ℝ)=k*(Fintype.card I:ℝ))
    (energy:(∑i,∑j∈univ.erase i,(∑r,B r i*B r j)^2)≤2*(Fintype.card E:ℝ))
    (total_pos:0<(Fintype.card E:ℝ)) :
    k*(Fintype.card I:ℝ) ≤ (B.rank:ℝ)*(k+2+(Fintype.card I:ℝ)*ε) := by
  let G := Bᵀ*B
  let d (i:I) := ∑ r,(B r i)^2
  have dn (i:I) : 0≤d i := sum_nonneg fun r _=>sq_nonneg _
  have total : ∑i,d i=(Fintype.card E:ℝ) := by
    dsimp only [d]; rw [sum_comm]; simp [rows]
  have diag (i:I) : G i i=d i := by simp [G,d,mul_apply,pow_two]
  have tr : G.trace=(Fintype.card E:ℝ) := by
    change (∑i,G i i)=_
    simpa only [diag] using total
  have bound (i:I) : d i≤k+(Fintype.card I:ℝ)*ε := by
    have small := single_le_sum (f:=fun j=>d j-(k-ε))
      (fun j (_:j∈(univ:Finset I))=>sub_nonneg.mpr (cols j)) (mem_univ i)
    rw [sum_sub_distrib,total,sum_const,card_univ,nsmul_eq_mul,size] at small
    linarith
  have ds : ∑i,(d i)^2 ≤ (k+(Fintype.card I:ℝ)*ε)*(Fintype.card E:ℝ) := by
    rw [←total,mul_sum]
    exact sum_le_sum fun i _=>by simpa [pow_two] using mul_le_mul_of_nonneg_right (bound i) (dn i)
  have symG : Gᵀ=G := by simp [G,transpose_mul]
  have herm : G.IsHermitian := by
    simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using symG
  have geq (i j:I) : G i j = ∑r,B r i*B r j := by simp [G,mul_apply]
  have split (i:I) : (G^2) i i =
      (∑j∈univ.erase i,(∑r,B r i*B r j)^2)+(d i)^2 := by
    rw [pow_two,mul_apply]
    calc (∑j,G i j*G j i) = ∑j,(G i j)^2 := by
            apply sum_congr rfl
            intro j _
            have s : G j i = G i j := congrFun (congrFun symG i) j
            rw [s,pow_two]
         _ = _ := by
            rw [←sum_erase_add _ _ (mem_univ i),diag]
            simp only [geq]
  have tr2 : (G^2).trace≤ (k+2+(Fintype.card I:ℝ)*ε)*(Fintype.card E:ℝ) := by
    change (∑i,(G^2) i i)≤_
    simp only [split,sum_add_distrib]
    linarith only [ds,energy]
  have gr : G.rank=B.rank := rank_transpose_mul_self B
  have rank := DesignSpectral.trace_sq_le_rank_trace_square herm
  rw [tr,gr] at rank
  have u := rank.trans (mul_le_mul_of_nonneg_left tr2 (by positivity))
  rw [pow_two,←mul_assoc] at u
  exact size ▸ (mul_le_mul_iff_left₀ total_pos).mp u

#print axioms approximate_trace_bound
end SharpDesign
