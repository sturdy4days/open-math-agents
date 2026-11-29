import SparseEnergy
import GramTrace

/-! The row-width-three energy estimate used in the scalar case of
Dvir–Garg–Oliveira–Solymosi, "Rank bounds for design matrices with block entries
and geometric applications", Claim 3.6. -/
namespace SharpDesign
open Finset
open scoped Classical
variable {E I : Type*} [Fintype E] [Fintype I]

theorem row_erase_energy (b:I→ℝ) (norm:(∑i,(b i)^2)=1)
    (width:(univ.filter fun i=>b i≠0).card≤3) :
    3*(∑i,∑j∈univ.erase i,(b i)^2*(b j)^2)≤2 := by
  have cs:=DesignSpectral.sum_sq_le_card_support (fun i=>(b i)^2)
  have supp : (univ.filter (fun i=>(b i)^2≠0))=(univ.filter (fun i=>b i≠0)) := by
    ext i; simp
  rw [supp,norm,one_pow] at cs
  have four : (1:ℝ) ≤ 3*(∑i,((b i)^2)^2) := cs.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast width) (sum_nonneg fun _ _=>sq_nonneg _))
  have row (i:I) : (∑j∈univ.erase i,(b i)^2*(b j)^2)+((b i)^2)^2=(b i)^2 := by
    have h:=sum_erase_add univ (fun j=>(b i)^2*(b j)^2) (mem_univ i)
    have rhs : (∑j,(b i)^2*(b j)^2)=(b i)^2 := by rw [←mul_sum,norm,mul_one]
    simpa only [sq] using h.trans rhs
  have eqn := sum_congr (s₁:= (univ:Finset I)) rfl (fun i _=>row i)
  rw [sum_add_distrib,norm] at eqn
  linarith

theorem sharp_gram_energy (B : Matrix E I ℝ)
    (norm:∀r,∑i,(B r i)^2=1) (width:∀r,(univ.filter fun i=>B r i≠0).card≤3)
    (overlap:∀i j:I,i≠j→(univ.filter fun r=>B r i≠0 ∧ B r j≠0).card≤3) :
    (∑i,∑j∈univ.erase i,(∑r,B r i*B r j)^2)≤2*(Fintype.card E:ℝ) := by
  calc
    _ ≤ ∑i,∑j∈univ.erase i,3*∑r,(B r i)^2*(B r j)^2 := by
      exact sum_le_sum fun i _ => sum_le_sum fun j hj =>
        RealDesign.column_pair_energy B i j (overlap i j (ne_of_mem_erase hj).symm)
    _ = ∑r,3*∑i,∑j∈univ.erase i,(B r i)^2*(B r j)^2 := by
      simp only [Finset.mul_sum]
      calc
        _ = ∑i,∑r,∑j∈univ.erase i,3*((B r i)^2*(B r j)^2) := sum_congr rfl fun i _=>sum_comm
        _ = _ := sum_comm
    _ ≤ ∑_r:E,(2:ℝ) := sum_le_sum fun r _=>row_erase_energy (B r) (norm r) (width r)
    _ = _ := by simp [mul_comm]

#print axioms sharp_gram_energy
end SharpDesign
