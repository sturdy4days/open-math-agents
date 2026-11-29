import Mathlib

/-! A positive diagonal scaling of a matrix with a balanced choice of distinguished nonzero entries.
A single-coordinate variation at an approximate minimizer of the logarithmic potential suffices. -/
namespace RealDesign
open Finset
open scoped BigOperators
variable {E I : Type*} [Fintype E] [Fintype I] [DecidableEq I]

private theorem weak_mass (b:E→I→ℝ) (nonneg:∀r j,0≤b r j) (a:E→I)
    (anchor:∀r,0<b r (a r)) {k:ℕ} (hk:0<k)
    (fiber:∀i,(univ.filter fun r=>a r=i).card=k) :
    ∃c:I→ℝ, (∀i,0<c i) ∧ ∀i, 3*(k:ℝ)/4 ≤ ∑r, b r i*c i/(∑j,b r j*c j) := by
  classical
  let Z (c:I→ℝ) (r:E) := ∑j,b r j*c j
  let P (c:I→ℝ) := ∑r, (Real.log (Z c r) - Real.log (c (a r)))
  let values : Set ℝ := {t | ∃c:I→ℝ, (∀i,0<c i) ∧ P c=t}
  have leZ {c:I→ℝ} (pos:∀i,0<c i) (r:E) (j:I) : b r j*c j≤Z c r :=
    single_le_sum (f:=fun i=>b r i*c i) (fun i _=>mul_nonneg (nonneg r i) (pos i).le) (mem_univ j)
  have zpos {c:I→ℝ} (pos:∀i,0<c i) (r:E) : 0<Z c r :=
    (mul_pos (anchor r) (pos (a r))).trans_le (leZ pos r (a r))
  have lower : BddBelow values := by
    refine ⟨∑r,Real.log (b r (a r)),?_⟩
    rintro t ⟨c,pos,rfl⟩
    apply sum_le_sum
    intro r _
    have h := Real.log_le_log (mul_pos (anchor r) (pos (a r))) (leZ pos r (a r))
    rw [Real.log_mul (anchor r).ne' (pos _).ne'] at h
    linarith
  have nonempty : values.Nonempty := ⟨P (fun _=>1),fun _=>1,fun _=>zero_lt_one,rfl⟩
  have kp : (0:ℝ)<k := by exact_mod_cast hk
  obtain ⟨t,⟨c,pos,rfl⟩,near⟩ := exists_lt_of_csInf_lt nonempty
    (show sInf values < sInf values + (k:ℝ)/100 by linarith)
  refine ⟨c,pos,?_⟩
  intro i
  let u : I→ℝ := fun j=>c j * (if j=i then 5/4 else 1)
  have pu (j:I) : 0<u j := by apply mul_pos (pos j); split <;> norm_num
  have delta : P c-(k:ℝ)/100 ≤ P u := by
    have hb := csInf_le lower (show P u∈values from ⟨u,pu,rfl⟩)
    linarith
  let w (r:E) := b r i * c i / Z c r
  have changeZ (r:E) : Z u r=Z c r*(1+w r/4) := by
    have he : ∀j:I,b r j*u j = b r j*c j+(if j=i then b r i*c i/4 else 0) := by
      intro j
      by_cases eq:j=i
      · subst j; simp [u]; ring
      · simp [u,eq]
    change (∑j,b r j*u j)=_
    simp_rw [he]
    rw [sum_add_distrib]
    simp only [sum_ite_eq',mem_univ,if_true]
    change Z c r + b r i*c i/4 = _
    dsimp [w]
    field_simp [(zpos pos r).ne']
  have step (r:E) : Real.log (Z u r) - Real.log (u (a r)) ≤
      (Real.log (Z c r) - Real.log (c (a r))) +
      (w r/4 - (if a r=i then Real.log (5/4) else 0)) := by
    have wn : 0≤w r := div_nonneg (mul_nonneg (nonneg r i) (pos i).le) (zpos pos r).le
    have plus : 0<1+w r/4 := by linarith
    have logle := Real.log_le_sub_one_of_pos plus
    rw [changeZ,Real.log_mul (zpos pos r).ne' plus.ne']
    by_cases eq:a r=i
    · simp only [u,eq,if_true,Real.log_mul (pos i).ne' (by norm_num : (5/4:ℝ)≠0)]
      linarith
    · simp only [u,eq,if_false,mul_one,sub_zero]
      linarith
  have total := sum_le_sum (s:=univ) (fun r _=>step r)
  have count : (∑r, if a r=i then Real.log (5/4) else 0) = (k:ℝ)*Real.log (5/4) := by
    rw [←sum_filter, sum_const, fiber, nsmul_eq_mul]
  rw [sum_add_distrib,sum_sub_distrib (f:=fun r=>w r/4),count, ←sum_div] at total
  change P u ≤ P c + _ at total
  have ll := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<5/4)
  norm_num at ll
  have gain := mul_le_mul_of_nonneg_left ll kp.le
  change 3*(k:ℝ)/4 ≤ ∑r,w r
  linarith

theorem weak_scaling (D : Matrix E I ℝ) (a:E→I)
    (anchor:∀r,D r (a r)≠0) {k:ℕ} (hk:0<k)
    (fiber:∀i,(univ.filter fun r=>a r=i).card=k) :
    ∃ row:E→ℝ, ∃col:I→ℝ, (∀r,0<row r) ∧ (∀i,0<col i) ∧
      (∀r,∑i,(row r*D r i*col i)^2=1) ∧ ∀i,3*(k:ℝ)/4≤∑r,(row r*D r i*col i)^2 := by
  classical
  obtain ⟨c,pos,mass⟩ := weak_mass (fun r j=>(D r j)^2) (fun r j=>sq_nonneg _) a
    (fun r=>sq_pos_of_ne_zero (anchor r)) hk fiber
  let Z (r:E) := ∑j,(D r j)^2*c j
  have zp (r:E) : 0<Z r := lt_of_lt_of_le (mul_pos (sq_pos_of_ne_zero (anchor r)) (pos _))
    (single_le_sum (f:=fun j=>(D r j)^2*c j) (fun j _=>mul_nonneg (sq_nonneg _) (pos j).le) (mem_univ (a r)))
  let row (r:E) := (Real.sqrt (Z r))⁻¹
  let col (i:I) := Real.sqrt (c i)
  have eq (r:E) (i:I) : (row r*D r i*col i)^2 = (D r i)^2*c i/Z r := by
    simp only [row,col,mul_pow,inv_pow,Real.sq_sqrt (zp _).le,Real.sq_sqrt (pos _).le,div_eq_mul_inv]
    ring
  refine ⟨row,col,fun r=>inv_pos.mpr (Real.sqrt_pos.mpr (zp r)),fun i=>Real.sqrt_pos.mpr (pos i),?_,?_⟩
  · intro r
    simp_rw [eq]
    rw [←sum_div]
    exact div_self (zp r).ne'
  · intro i
    simpa only [eq] using mass i

#print axioms weak_scaling
end RealDesign
