import Mathlib
import Plane

namespace QuinticSurface
open MvPolynomial Erdos101QuinticAudit

abbrev Ternary := MvPolynomial (Fin 3) ℂ

/-- The cubic whose zeros describe collinear triples on the normalized quintic graph. -/
noncomputable def surface (a b : ℂ) : Ternary :=
  let x := (X 0 : Ternary)
  let y := (X 1 : Ternary)
  let z := (X 2 : Ternary)
  (x+y+z)*(x^2+y^2+z^2) + x*y*z + C a*(x+y+z) + C b

theorem eval_surface (a b x y z : ℂ) :
    eval ![x,y,z] (surface a b) = F a b x y z := by
  simp [surface, F, H]
  ring

theorem surface_ne_constant (a b c : ℂ) : surface a b ≠ C c := by
  intro eq
  have eqn (t : ℂ) : t^3+a*t+b=c := by
    have h := congrArg (eval ![t,(0:ℂ),0]) eq
    simpa [eval_surface,F,H] using h
  have six : (6:ℂ)=0 := by
    linear_combination eqn 3 - 3*(eqn 2) + 3*(eqn 1) - eqn 0
  norm_num at six

private theorem add_le {p q : Ternary} {d : ℕ}
    (h : p.totalDegree ≤ d) (k : q.totalDegree ≤ d) : (p+q).totalDegree ≤ d :=
  (totalDegree_add ..).trans (max_le h k)

theorem degree_le (a b : ℂ) : (surface a b).totalDegree ≤ 3 := by
  let x := (X 0 : Ternary)
  let y := (X 1 : Ternary)
  let z := (X 2 : Ternary)
  have lin : (x+y+z).totalDegree ≤ 1 := by
    apply add_le (add_le _ _) _ <;> simp [x,y,z]
  have quad : (x^2+y^2+z^2).totalDegree ≤ 2 := by
    apply add_le (add_le _ _) _ <;> simp [x,y,z]
  have prod : (x*y*z).totalDegree ≤ 3 := by
    have xy := totalDegree_mul x y
    have xyz := totalDegree_mul (x*y) z
    simp [x,y,z] at xy xyz ⊢
    omega
  change ((x+y+z)*(x^2+y^2+z^2) + x*y*z + C a*(x+y+z) + C b).totalDegree ≤ 3
  apply add_le (add_le (add_le _ prod) _) (by simp)
  · exact (totalDegree_mul ..).trans (Nat.add_le_add lin quad)
  · have := totalDegree_mul (C a : Ternary) (x+y+z)
    simp at this
    omega

#print axioms eval_surface
#print axioms surface_ne_constant
#print axioms degree_le
end QuinticSurface
