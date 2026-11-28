import ChartConclusion
import RegularWitness

/-! Away from every proper algebraic exceptional subset of the quintic surface
there is a regular point with no separated analytic-coordinate graph chart. -/

namespace QuinticChart
open MvPolynomial QuinticTop

theorem no_regular_additive_chart_avoiding (a b : ℂ) (E : Ternary ℂ)
    (proper : ¬ quinticSurface a b ∣ E) :
    ∃ w : Fin 3 → ℂ, eval w (quinticSurface a b) = 0 ∧ eval w E ≠ 0 ∧
      (∀ i : Fin 3, eval w (pderiv i (quinticSurface a b)) ≠ 0) ∧
      ¬ RegularAdditiveAt (quinticSurface a b) (w 0) (w 1) (w 2) := by
  obtain ⟨w,onSurface,derivatives,nonzero,offE⟩ := quintic_regular_avoiding a b E proper
  refine ⟨w,onSurface,offE,derivatives,?_⟩
  intro chart
  have zero := regularAdditiveAt_zero chart
  have point : (![w 0,w 1,w 2] : Fin 3 → ℂ) = w := by
    funext i
    fin_cases i <;> rfl
  rw [point] at zero
  exact nonzero zero

/-- No polynomial whose restriction to the surface is nonzero can remove
all of the points obstructing an additive chart. -/
theorem no_exceptional_polynomial (a b : ℂ) :
    ¬ ∃ E : Ternary ℂ, ¬quinticSurface a b ∣ E ∧
      ∀ w : Fin 3 → ℂ, eval w (quinticSurface a b)=0 → eval w E≠0 →
        RegularAdditiveAt (quinticSurface a b) (w 0) (w 1) (w 2) := by
  rintro ⟨E,proper,charts⟩
  obtain ⟨w,onSurface,offE,_,noChart⟩ := no_regular_additive_chart_avoiding a b E proper
  exact noChart (charts w onSurface offE)

#print axioms no_regular_additive_chart_avoiding
#print axioms no_exceptional_polynomial
end QuinticChart
