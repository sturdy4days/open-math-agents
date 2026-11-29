import Mathlib

/-! A positive diagonal scaling of a matrix with a balanced choice of distinguished nonzero entries.
A single-coordinate variation at an approximate minimizer of the logarithmic potential suffices. -/
namespace SharpDesign
open Finset
open scoped BigOperators
variable {E I : Type*} [Fintype E] [Fintype I] [DecidableEq I]

private theorem near_mass (b:E→I→ℝ) (nonneg:∀r j,0≤b r j) (a:E→I)
    (anchor:∀r,0<b r (a r)) {k:ℕ} (hk:0<k)
    (fiber:∀i,(univ.filter fun r=>a r=i).card=k) (ε:ℝ) (hε:0<ε) :
    ∃c:I→ℝ, (∀i,0<c i) ∧ ∀i, ((k:ℝ)-ε) ≤ ∑r, b r i*c i/(∑j,b r j*c j) := by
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
  let h := ε/(2*(k:ℝ))
  have hp : 0<h := by dsimp [h]; positivity
  have heps : 2*(k:ℝ)*h=ε := by dsimp [h]; field_simp
  have one : 0<1+h := by linarith
  obtain ⟨t,⟨c,pos,rfl⟩,near⟩ := exists_lt_of_csInf_lt nonempty
    (show sInf values < sInf values + (k:ℝ)*h^2 by exact lt_add_of_pos_right _ (mul_pos kp (sq_pos_of_pos hp)))
  refine ⟨c,pos,?_⟩
  intro i
  let u : I→ℝ := fun j=>c j * (if j=i then 1+h else 1)
  have pu (j:I) : 0<u j := by apply mul_pos (pos j); split <;> positivity
  have delta : P c-(k:ℝ)*h^2 ≤ P u := by
    have hb := csInf_le lower (show P u∈values from ⟨u,pu,rfl⟩)
    linarith
  let w (r:E) := b r i * c i / Z c r
  have changeZ (r:E) : Z u r=Z c r*(1+h*w r) := by
    have he : ∀j:I,b r j*u j = b r j*c j+(if j=i then h*(b r i*c i) else 0) := by
      intro j
      by_cases eq:j=i
      · subst j; simp [u]; ring
      · simp [u,eq]
    change (∑j,b r j*u j)=_
    simp_rw [he]
    rw [sum_add_distrib]
    simp only [sum_ite_eq',mem_univ,if_true]
    change Z c r + h*(b r i*c i) = _
    dsimp [w]
    field_simp [(zpos pos r).ne']
  have step (r:E) : Real.log (Z u r) - Real.log (u (a r)) ≤
      (Real.log (Z c r) - Real.log (c (a r))) +
      (h*w r - (if a r=i then Real.log (1+h) else 0)) := by
    have wn : 0≤w r := div_nonneg (mul_nonneg (nonneg r i) (pos i).le) (zpos pos r).le
    have plus : 0<1+h*w r := by positivity
    have logle := Real.log_le_sub_one_of_pos plus
    rw [changeZ,Real.log_mul (zpos pos r).ne' plus.ne']
    by_cases eq:a r=i
    · simp only [u,eq,if_true,Real.log_mul (pos i).ne' one.ne']
      linarith
    · simp only [u,eq,if_false,mul_one,sub_zero]
      linarith
  have total := sum_le_sum (s:=univ) (fun r _=>step r)
  have count : (∑r, if a r=i then Real.log (1+h) else 0) = (k:ℝ)*Real.log (1+h) := by
    rw [←sum_filter, sum_const, fiber, nsmul_eq_mul]
  rw [sum_add_distrib,sum_sub_distrib (f:=fun r=>h*w r),count, ←mul_sum] at total
  change P u ≤ P c + _ at total
  have lowerLog : h-h^2 ≤ Real.log (1+h) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos one)
    have gap : (h-h^2)*(1+h) ≤ (1+h)-1 := by nlinarith [pow_pos hp 3]
    exact (le_of_mul_le_mul_right (a:=1+h) (by
      rw [sub_mul (1:ℝ) (1+h)⁻¹ (1+h),inv_mul_cancel₀ one.ne',one_mul]
      exact gap) one)
  have gain := mul_le_mul_of_nonneg_left lowerLog kp.le
  change (k:ℝ)-ε ≤ ∑r,w r
  apply (le_of_mul_le_mul_left (a:=h) _ hp)
  nlinarith only [total,delta,gain,congrArg (fun x:ℝ=>h*x) heps]

theorem near_scaling (D : Matrix E I ℝ) (a:E→I)
    (anchor:∀r,D r (a r)≠0) {k:ℕ} (hk:0<k)
    (fiber:∀i,(univ.filter fun r=>a r=i).card=k) (ε:ℝ) (hε:0<ε) :
    ∃ row:E→ℝ, ∃col:I→ℝ, (∀r,0<row r) ∧ (∀i,0<col i) ∧
      (∀r,∑i,(row r*D r i*col i)^2=1) ∧ ∀i,((k:ℝ)-ε)≤∑r,(row r*D r i*col i)^2 := by
  classical
  obtain ⟨c,pos,mass⟩ := near_mass (fun r j=>(D r j)^2) (fun r j=>sq_nonneg _) a
    (fun r=>sq_pos_of_ne_zero (anchor r)) hk fiber ε hε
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

#print axioms near_scaling
end SharpDesign
