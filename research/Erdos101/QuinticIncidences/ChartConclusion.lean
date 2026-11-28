import QuotientFormula
import ChartRatio

/-! The cleared mixed-derivative numerator vanishes throughout any regular
open product chart on which the implicit and additive equations both hold. -/

noncomputable section
namespace QuinticChart
open Filter Topology MvPolynomial QuinticTop

theorem additive_chart_zero (F : Poly) (g : ℂ → ℂ → ℂ) (φ ψ χ : ℂ → ℂ)
    {U V : Set ℂ} (uo : IsOpen U) (vo : IsOpen V)
    (gx : ∀ s ∈ U, ∀ t ∈ V, DifferentiableAt ℂ (fun r => g r t) s)
    (gy : ∀ s ∈ U, ∀ t ∈ V, DifferentiableAt ℂ (fun r => g s r) t)
    (diffφ : ∀ s ∈ U, DifferentiableAt ℂ φ s)
    (diffψ : ∀ t ∈ V, DifferentiableAt ℂ ψ t)
    (diffχ : ∀ s ∈ U, ∀ t ∈ V, DifferentiableAt ℂ χ (g s t))
    (onGraph : ∀ s ∈ U, ∀ t ∈ V, chartEval g s t F=0)
    (additive : ∀ s ∈ U, ∀ t ∈ V, φ s + ψ t + χ (g s t)=0)
    (reg : ∀ s ∈ U, ∀ t ∈ V, chartEval g s t (pderiv 0 F)≠0 ∧
      chartEval g s t (pderiv 1 F)≠0 ∧ chartEval g s t (pderiv 2 F)≠0)
    (φ0 : ∀ s ∈ U, deriv φ s ≠ 0) (ψ0 : ∀ t ∈ V, deriv ψ t ≠ 0)
    {x y : ℂ} (hx : x ∈ U) (hy : y ∈ V) : chartEval g x y (numerator F) = 0 := by
  have ratio (s : ℂ) (hs : s ∈ U) (t : ℂ) (ht : t ∈ V) :
      chartEval g s t (pderiv 0 F) / chartEval g s t (pderiv 1 F) = deriv φ s / deriv ψ t := by
    apply AdditiveChart.regular_chart_ratio F (g:=g) (φ:=φ) (ψ:=ψ) (χ:=χ)
      (gx s hs t ht).hasDerivAt (gy s hs t ht).hasDerivAt (diffφ s hs).hasDerivAt
      (diffψ t ht).hasDerivAt (diffχ s hs t ht).hasDerivAt
    · filter_upwards [uo.mem_nhds hs] with r hr
      exact onGraph r hr t ht
    · filter_upwards [vo.mem_nhds ht] with r hr
      exact onGraph s hs r hr
    · filter_upwards [uo.mem_nhds hs] with r hr
      exact additive r hr t ht
    · filter_upwards [vo.mem_nhds ht] with r hr
      exact additive s hs r hr
    · exact (reg s hs t ht).2.1
    · exact ψ0 t ht
  apply graph_separated_zero F g x y (u:=deriv φ) (v:=deriv ψ)
  · filter_upwards [vo.mem_nhds hy] with t ht
    refine ⟨gx x hx t ht, ?_⟩
    filter_upwards [uo.mem_nhds hx] with s hs
    exact onGraph s hs t ht
  · exact gy x hx y hy
  · filter_upwards [vo.mem_nhds hy] with t ht
    exact reg x hx t ht
  · filter_upwards [vo.mem_nhds hy] with t ht
    filter_upwards [uo.mem_nhds hx] with s hs
    exact ratio s hs t ht
  · exact φ0 x hx
  · filter_upwards [vo.mem_nhds hy] with t ht
    exact ψ0 t ht

/-- A differentiable additive chart on an open rectangle about a given surface point.
The first two additive coordinates have nonzero derivatives, and all three
polynomial partial derivatives are nonzero along the chart. -/
def RegularAdditiveAt (F : Poly) (x y z : ℂ) : Prop :=
  ∃ (g : ℂ → ℂ → ℂ) (φ ψ χ : ℂ → ℂ) (U V : Set ℂ),
    g x y = z ∧ x ∈ U ∧ y ∈ V ∧ IsOpen U ∧ IsOpen V ∧
    (∀ s ∈ U, ∀ t ∈ V, DifferentiableAt ℂ (fun r => g r t) s) ∧
    (∀ s ∈ U, ∀ t ∈ V, DifferentiableAt ℂ (fun r => g s r) t) ∧
    (∀ s ∈ U, DifferentiableAt ℂ φ s) ∧
    (∀ t ∈ V, DifferentiableAt ℂ ψ t) ∧
    (∀ s ∈ U, ∀ t ∈ V, DifferentiableAt ℂ χ (g s t)) ∧
    (∀ s ∈ U, ∀ t ∈ V, chartEval g s t F = 0) ∧
    (∀ s ∈ U, ∀ t ∈ V, φ s + ψ t + χ (g s t) = 0) ∧
    (∀ s ∈ U, ∀ t ∈ V, chartEval g s t (pderiv 0 F) ≠ 0 ∧
      chartEval g s t (pderiv 1 F) ≠ 0 ∧ chartEval g s t (pderiv 2 F) ≠ 0) ∧
    (∀ s ∈ U, deriv φ s ≠ 0) ∧ (∀ t ∈ V, deriv ψ t ≠ 0)

theorem regularAdditiveAt_zero {F : Poly} {x y z : ℂ} (chart : RegularAdditiveAt F x y z) :
    MvPolynomial.eval ![x,y,z] (numerator F) = 0 := by
  obtain ⟨g,φ,ψ,χ,U,V,hz,hx,hy,uo,vo,gx,gy,dφ,dψ,dχ,onG,add,reg,φ0,ψ0⟩ := chart
  simpa only [chartEval,hz] using additive_chart_zero F g φ ψ χ uo vo gx gy dφ dψ dχ onG add reg φ0 ψ0 hx hy

#print axioms regularAdditiveAt_zero
#print axioms additive_chart_zero
end QuinticChart
