import CubicOperator
import AdditiveChart
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The mixed logarithmic derivative of the implicit slope ratio. All evaluations
use the same cleared numerator as the leading-form obstruction. -/

namespace QuinticChart
open Filter Topology MvPolynomial QuinticTop

abbrev Poly := MvPolynomial (Fin 3) ℂ

/-- The x-logarithmic derivative of X/Y is the cleared tangent quotient N/D. -/
theorem first_quotient (F : Poly) (E : ℂ → Poly →+* ℂ) (x : ℂ)
    (dx : ∀ p, HasDerivAt (fun s => E s p) (E x (xOp F p) / E x (pderiv 2 F)) x)
    (x0 : E x (pderiv 0 F) ≠ 0) (y0 : E x (pderiv 1 F) ≠ 0)
    (z0 : E x (pderiv 2 F) ≠ 0) :
    deriv (fun s => E s (pderiv 0 F) / E s (pderiv 1 F)) x /
      (E x (pderiv 0 F) / E x (pderiv 1 F)) = E x (firstN F) / E x (firstD F) := by
  have h := (dx (pderiv 0 F)).fun_div (dx (pderiv 1 F)) y0
  rw [h.deriv]
  simp only [firstN,firstD,map_sub,map_mul]
  field_simp

/-- Differentiate the logarithmic x derivative along the y line of a chart.
This logarithmic derivative is formed by division and requires no choice of
a branch of the complex logarithm. -/
theorem mixed_quotient (F : Poly) (E : ℂ → ℂ → Poly →+* ℂ) (x y : ℂ)
    (dx : ∀ᶠ t in 𝓝 y, ∀ p, HasDerivAt (fun s => E s t p)
      (E x t (xOp F p) / E x t (pderiv 2 F)) x)
    (dy : ∀ p, HasDerivAt (fun t => E x t p) (E x y (yOp F p) / E x y (pderiv 2 F)) y)
    (regular : ∀ᶠ t in 𝓝 y, E x t (pderiv 0 F) ≠ 0 ∧ E x t (pderiv 1 F) ≠ 0 ∧ E x t (pderiv 2 F) ≠ 0) :
    HasDerivAt (fun t => deriv (fun s => E s t (pderiv 0 F) / E s t (pderiv 1 F)) x /
      (E x t (pderiv 0 F) / E x t (pderiv 1 F)))
      (E x y (numerator F) / (E x y (pderiv 2 F) * (E x y (firstD F))^2)) y := by
  have near : (fun t => deriv (fun s => E s t (pderiv 0 F) / E s t (pderiv 1 F)) x /
      (E x t (pderiv 0 F) / E x t (pderiv 1 F))) =ᶠ[𝓝 y] fun t => E x t (firstN F) / E x t (firstD F) := by
    filter_upwards [dx,regular] with t d r
    exact first_quotient F (fun s => E s t) x d r.1 r.2.1 r.2.2
  have reg := regular.self_of_nhds
  have dn : E x y (firstD F) ≠ 0 := by
    simp only [firstD,map_mul]
    exact mul_ne_zero (mul_ne_zero reg.2.2 reg.1) reg.2.1
  have h := (dy (firstN F)).fun_div (dy (firstD F)) dn
  have coeff :
      ((E x y (yOp F (firstN F)) / E x y (pderiv 2 F)) * E x y (firstD F)
        - E x y (firstN F) * (E x y (yOp F (firstD F)) / E x y (pderiv 2 F))) /
          (E x y (firstD F))^2 =
      E x y (numerator F) / (E x y (pderiv 2 F) * (E x y (firstD F))^2) := by
    simp only [numerator,map_mul,map_sub]
    field_simp [reg.2.2]
  rw [←coeff]
  exact h.congr_of_eventuallyEq near

/-- A zero mixed logarithmic derivative at a regular point forces the
evaluated polynomial numerator to vanish. -/
theorem numerator_zero (F : Poly) (E : ℂ → ℂ → Poly →+* ℂ) (x y : ℂ)
    (dx : ∀ᶠ t in 𝓝 y, ∀ p, HasDerivAt (fun s => E s t p)
      (E x t (xOp F p) / E x t (pderiv 2 F)) x)
    (dy : ∀ p, HasDerivAt (fun t => E x t p) (E x y (yOp F p) / E x y (pderiv 2 F)) y)
    (regular : ∀ᶠ t in 𝓝 y, E x t (pderiv 0 F) ≠ 0 ∧ E x t (pderiv 1 F) ≠ 0 ∧ E x t (pderiv 2 F) ≠ 0)
    (flat : HasDerivAt (fun t => deriv (fun s => E s t (pderiv 0 F) / E s t (pderiv 1 F)) x /
      (E x t (pderiv 0 F) / E x t (pderiv 1 F))) 0 y) : E x y (numerator F) = 0 := by
  have z := (mixed_quotient F E x y dx dy regular).unique flat
  have reg := regular.self_of_nhds
  apply (div_eq_zero_iff.mp z).resolve_right
  simp [firstD,reg.1,reg.2.1,reg.2.2]

/-- Evaluation on the implicit graph z=g(x,y). -/
noncomputable abbrev chartEval (g : ℂ → ℂ → ℂ) (x y : ℂ) : Poly →+* ℂ :=
  eval ![x,y,g x y]

theorem eval_dx (F p : Poly) (g : ℂ → ℂ → ℂ) (x y : ℂ)
    (diff : DifferentiableAt ℂ (fun s => g s y) x)
    (onGraph : ∀ᶠ s in 𝓝 x, chartEval g s y F=0)
    (regular : chartEval g x y (pderiv 2 F) ≠ 0) :
    HasDerivAt (fun s => chartEval g s y p)
      (chartEval g x y (xOp F p) / chartEval g x y (pderiv 2 F)) x := by
  have f := AdditiveChart.path_x F (y:=y) diff.hasDerivAt
  have flat : HasDerivAt (fun s => AdditiveChart.atPoint F s y (g s y)) 0 x :=
    (hasDerivAt_const x 0).congr_of_eventuallyEq onGraph
  have tangent := f.unique flat
  change chartEval g x y (pderiv 0 F) +
    chartEval g x y (pderiv 2 F)*deriv (fun s => g s y) x = 0 at tangent
  have hp := AdditiveChart.path_x p (y:=y) diff.hasDerivAt
  convert hp using 1
  change chartEval g x y (xOp F p) / chartEval g x y (pderiv 2 F) =
    chartEval g x y (pderiv 0 p) + chartEval g x y (pderiv 2 p)*deriv (fun s => g s y) x
  rw [div_eq_iff regular]
  simp only [xOp,map_mul,map_sub]
  linear_combination -(chartEval g x y (pderiv 2 p))*tangent

theorem eval_dy (F p : Poly) (g : ℂ → ℂ → ℂ) (x y : ℂ)
    (diff : DifferentiableAt ℂ (fun t => g x t) y)
    (onGraph : ∀ᶠ t in 𝓝 y, chartEval g x t F=0)
    (regular : chartEval g x y (pderiv 2 F) ≠ 0) :
    HasDerivAt (fun t => chartEval g x t p)
      (chartEval g x y (yOp F p) / chartEval g x y (pderiv 2 F)) y := by
  have f := AdditiveChart.path_y F (x:=x) diff.hasDerivAt
  have flat : HasDerivAt (fun t => AdditiveChart.atPoint F x t (g x t)) 0 y :=
    (hasDerivAt_const y 0).congr_of_eventuallyEq onGraph
  have tangent := f.unique flat
  change chartEval g x y (pderiv 1 F) +
    chartEval g x y (pderiv 2 F)*deriv (fun t => g x t) y = 0 at tangent
  have hp := AdditiveChart.path_y p (x:=x) diff.hasDerivAt
  convert hp using 1
  change chartEval g x y (yOp F p) / chartEval g x y (pderiv 2 F) =
    chartEval g x y (pderiv 1 p) + chartEval g x y (pderiv 2 p)*deriv (fun t => g x t) y
  rw [div_eq_iff regular]
  simp only [yOp,map_mul,map_sub]
  linear_combination -(chartEval g x y (pderiv 2 p))*tangent

/-- The same numerator used in the polynomial obstruction vanishes on every
regular differentiable graph with separated x/y slope ratio near the point. -/
theorem graph_separated_zero (F : Poly) (g : ℂ → ℂ → ℂ) (x y : ℂ) {u v : ℂ → ℂ}
    (hxs : ∀ᶠ t in 𝓝 y, DifferentiableAt ℂ (fun s => g s t) x ∧ ∀ᶠ s in 𝓝 x, chartEval g s t F=0)
    (hys : DifferentiableAt ℂ (fun t => g x t) y)
    (regular : ∀ᶠ t in 𝓝 y, chartEval g x t (pderiv 0 F)≠0 ∧ chartEval g x t (pderiv 1 F)≠0 ∧ chartEval g x t (pderiv 2 F)≠0)
    (localRatio : ∀ᶠ t in 𝓝 y, (fun s => chartEval g s t (pderiv 0 F) / chartEval g s t (pderiv 1 F)) =ᶠ[𝓝 x] (fun s => u s / v t))
    (u0 : u x ≠ 0) (v0 : ∀ᶠ t in 𝓝 y, v t ≠ 0) : chartEval g x y (numerator F)=0 := by
  apply numerator_zero F (chartEval g) x y _ _ regular
    (AdditiveChart.separated_mixed localRatio u0 v0)
  · filter_upwards [hxs,regular] with t h r
    exact fun p => eval_dx F p g x t h.1 h.2 r.2.2
  · have onGraph : ∀ᶠ t in 𝓝 y, chartEval g x t F=0 := by
      filter_upwards [hxs] with t h
      exact h.2.self_of_nhds
    exact fun p => eval_dy F p g x y hys onGraph regular.self_of_nhds.2.2

#print axioms graph_separated_zero
#print axioms mixed_quotient
#print axioms numerator_zero
end QuinticChart
