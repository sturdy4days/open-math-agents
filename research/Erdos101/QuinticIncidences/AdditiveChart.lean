import Mathlib

/-! Necessary local differential identities for an additive coordinate chart on a polynomial surface. -/
namespace AdditiveChart
open Filter Topology MvPolynomial
open scoped BigOperators
noncomputable section

/-- A separated ratio has vanishing mixed logarithmic derivative on any product neighbourhood. -/
theorem separated_mixed {R : ℂ → ℂ → ℂ} {u v : ℂ → ℂ} {x y : ℂ}
    (localRatio : ∀ᶠ t in 𝓝 y, (fun s => R s t) =ᶠ[𝓝 x] (fun s => u s / v t))
    (u0 : u x ≠ 0) (v0 : ∀ᶠ t in 𝓝 y, v t ≠ 0) :
    HasDerivAt (fun t => deriv (fun s => R s t) x / R x t) 0 y := by
  apply (hasDerivAt_const y (deriv u x / u x)).congr_of_eventuallyEq
  filter_upwards [localRatio, v0] with t eq vt
  rw [eq.deriv_eq, deriv_div_const]
  have e : R x t = u x / v t := eq.self_of_nhds
  rw [e]; field_simp

/-- The polynomial chain rule along an arbitrary differentiable curve in a finite product. -/
theorem along {ι : Type*} [Fintype ι] [DecidableEq ι] (p : MvPolynomial ι ℂ)
    {f : ι → ℂ → ℂ} {df : ι → ℂ} {t : ℂ} (hd : ∀ i, HasDerivAt (f i) (df i) t) :
    HasDerivAt (fun τ => eval (fun i => f i τ) p)
      (∑ i, eval (fun j => f j t) (pderiv i p) * df i) t := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (hasDerivAt_const t a)
  | add p q hp hq =>
    convert hp.add hq using 1 <;> first | rfl' | skip
    · funext s; simp [Pi.add_apply]
    · simp [add_mul,Finset.sum_add_distrib]
  | mul_X p k hp =>
    convert hp.mul (hd k) using 1 <;> first | rfl' | skip
    · funext s; simp [Pi.mul_apply]
    · have e (i : ι) : eval (fun j => f j t) (pderiv i (X k : MvPolynomial ι ℂ)) =
          if k = i then 1 else 0 := by
        by_cases h : k = i
        · subst k; simp
        · simp [pderiv_X_of_ne h,h]
      simp only [pderiv_mul,map_add,map_mul,eval_X,e,add_mul,Finset.sum_add_distrib]
      simp_rw [show ∀ i, eval (fun j => f j t) (pderiv i p) * f k t * df i =
           (eval (fun j => f j t) (pderiv i p) * df i) * f k t by intro i; ring]
      simp [Finset.sum_mul, mul_ite, ite_mul]

abbrev Poly := MvPolynomial (Fin 3) ℂ
abbrev atPoint (p : Poly) (x y z : ℂ) : ℂ := eval ![x,y,z] p

theorem path_x (p : Poly) {x y : ℂ} {g : ℂ → ℂ} {g' : ℂ} (hs : HasDerivAt g g' x) :
    HasDerivAt (fun s => atPoint p s y (g s))
      (atPoint (pderiv 0 p) x y (g x) + atPoint (pderiv 2 p) x y (g x)*g') x := by
  let f : Fin 3 → ℂ → ℂ := ![id, fun _ => y, g]
  let df : Fin 3 → ℂ := ![1,0,g']
  have h : ∀ i, HasDerivAt (f i) (df i) x := by
    intro i; fin_cases i
    · exact hasDerivAt_id _
    · exact hasDerivAt_const _ _
    · exact hs
  convert along p h using 1
  · funext s; apply congrArg (fun (v : Fin 3 → ℂ) => eval v p); funext i; fin_cases i <;> rfl
  · have v : (fun j => f j x) = ![x,y,g x] := by funext i; fin_cases i <;> rfl
    simp [Fin.sum_univ_succ, v, df, atPoint]

theorem path_y (p : Poly) {x y : ℂ} {g : ℂ → ℂ} {g' : ℂ} (hs : HasDerivAt g g' y) :
    HasDerivAt (fun t => atPoint p x t (g t))
      (atPoint (pderiv 1 p) x y (g y) + atPoint (pderiv 2 p) x y (g y)*g') y := by
  let f : Fin 3 → ℂ → ℂ := ![fun _ => x, id, g]
  let df : Fin 3 → ℂ := ![0,1,g']
  have h : ∀ i, HasDerivAt (f i) (df i) y := by
    intro i; fin_cases i
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_id _
    · exact hs
  convert along p h using 1
  · funext t; apply congrArg (fun (v : Fin 3 → ℂ) => eval v p); funext i; fin_cases i <;> rfl
  · have v : (fun j => f j y) = ![x,y,g y] := by funext i; fin_cases i <;> rfl
    simp [Fin.sum_univ_succ, v, df, atPoint]

#print axioms separated_mixed
#print axioms along
end
end AdditiveChart
