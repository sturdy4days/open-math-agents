import Mathlib

/-! A polynomial of total degree one in three variables defines a nonconstant affine form. -/
namespace QuinticAffine

open MvPolynomial

private theorem support_shape {p : MvPolynomial (Fin 3) ℂ} (h : p.totalDegree = 1)
    {d : Fin 3 →₀ ℕ} (hd : d ∈ p.support) :
    d = 0 ∨ d = Finsupp.single 0 1 ∨ d = Finsupp.single 1 1 ∨ d = Finsupp.single 2 1 := by
  have le := le_totalDegree hd
  rw [h, d.sum_fintype (fun _ e => e) (fun _ => rfl), Fin.sum_univ_three] at le
  by_cases v0 : d 0 = 1
  · right; left; ext i; fin_cases i <;> simp <;> omega
  by_cases v1 : d 1 = 1
  · right; right; left; ext i; fin_cases i <;> simp <;> omega
  by_cases v2 : d 2 = 1
  · right; right; right; ext i; fin_cases i <;> simp <;> omega
  · left; ext i; fin_cases i <;> simp <;> omega

theorem affine_of_totalDegree_one (p : MvPolynomial (Fin 3) ℂ) (h : p.totalDegree = 1) :
    ∃ A B C D : ℂ, (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) ∧
      ∀ x y z : ℂ, MvPolynomial.eval ![x,y,z] p = A*x+B*y+C*z+D := by
  classical
  let e (i : Fin 3) : Fin 3 →₀ ℕ := Finsupp.single i 1
  let a := p.coeff (e 0)
  let b := p.coeff (e 1)
  let c := p.coeff (e 2)
  let d := p.coeff 0
  have zne (i : Fin 3) : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single i 1 :=
    Ne.symm (Finsupp.single_ne_zero.mpr (by decide))
  have rep : p = C a * X 0 + C b * X 1 + C c * X 2 + C d := by
    ext k
    simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C]
    change p.coeff k = a * (if e 0 = k then 1 else 0) + b * (if e 1 = k then 1 else 0) +
      c * (if e 2 = k then 1 else 0) + (if 0 = k then d else 0)
    by_cases vk : k ∈ p.support
    · rcases support_shape h vk with rfl | rfl | rfl | rfl <;> simp +decide [e, a, b, c, d, Finsupp.single_eq_single_iff, zne]
    · have hk : p.coeff k = 0 := notMem_support_iff.mp vk
      by_cases z : 0 = k
      · subst k; simp +decide [e, a, b, c, d]
      by_cases i : e 0 = k
      · subst k; simp +decide [e, a, b, c, d, Finsupp.single_eq_single_iff, zne]
      by_cases j : e 1 = k
      · subst k; simp +decide [e, a, b, c, d, Finsupp.single_eq_single_iff, zne]
      by_cases l : e 2 = k
      · subst k; simp +decide [e, a, b, c, d, Finsupp.single_eq_single_iff, zne]
      simp [z,i,j,l,hk]
  refine ⟨a,b,c,d,?_,?_⟩
  · by_contra! neg
    obtain ⟨ha,hb,hc⟩ := neg
    have eq : p = C d := by simpa [ha,hb,hc] using rep
    rw [eq, totalDegree_C] at h
    omega
  · intro x y z
    have eq := congrArg (MvPolynomial.eval ![x,y,z]) rep
    simpa using eq

#print axioms affine_of_totalDegree_one
end QuinticAffine
