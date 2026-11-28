import FullQuintic
import Irreducibility

/-! Algebraic hypotheses for the Elekes–Szabó incidence dichotomy applied to depressed
quintic graphs. The affine-chart exclusion uses the certificate of contributor 596050 in
desk note 223582, following Jipatsu's graph reduction. -/

namespace QuinticTop
open MvPolynomial CompleteCubic

private theorem surface_eq (a b : ℂ) : quinticSurface a b = QuinticSurface.surface a b := by
  unfold quinticSurface QuinticSurface.surface H
  ring

theorem eval_quinticSurface (a b x y z : ℂ) :
    eval ![x,y,z] (quinticSurface a b) = Erdos101QuinticAudit.F a b x y z := by
  rw [surface_eq, QuinticSurface.eval_surface]

theorem quintic_irreducible (a b : ℂ) : Irreducible (quinticSurface a b) := by
  rw [surface_eq]
  exact QuinticSurface.irreducible_surface a b

theorem quintic_partial_ne_zero (a b : ℂ) (i : Fin 3) :
    pderiv i (quinticSurface a b) ≠ 0 := by
  intro eq
  have at0 := congrArg (eval (fun _ : Fin 3 => (0:ℂ))) eq
  have at1 := congrArg (eval (fun _ : Fin 3 => (1:ℂ))) eq
  fin_cases i <;>
    simp (config := { decide := true }) [quinticSurface, H, pderiv_mul, Pi.single_apply, pderiv_one, pow_succ] at at0 at1 <;>
    (have impossible : (10:ℂ) = 0 := by linear_combination at1-at0
     norm_num at impossible)

/-- The ternary incidence polynomial of every depressed monic quintic is irreducible,
has all three partial derivatives nonzero, and does not divide its mixed numerator. -/
theorem quintic_geometry (a b : ℂ) :
    Irreducible (quinticSurface a b) ∧
      (∀ i : Fin 3, pderiv i (quinticSurface a b) ≠ 0) ∧
      ¬(quinticSurface a b) ∣ numerator (quinticSurface a b) :=
  ⟨quintic_irreducible a b, quintic_partial_ne_zero a b, quintic_numerator_not_dvd a b⟩

#print axioms quintic_geometry
end QuinticTop
