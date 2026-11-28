import AdditiveChart

/-! A regular additive-coordinate graph chart forces the gradient quotient
to separate as a product of one-variable functions. -/
namespace AdditiveChart
open Filter Topology MvPolynomial
noncomputable section

private theorem zero_of_constant_germ {f : ℂ → ℂ} {df t : ℂ}
    (h : HasDerivAt f df t) (hg : f =ᶠ[𝓝 t] fun _ => 0) : df = 0 :=
  h.unique ((hasDerivAt_const t 0).congr_of_eventuallyEq hg)

private theorem add_coord {t dφ dg dχ c : ℂ} {φ χ g : ℂ → ℂ}
    (hφ : HasDerivAt φ dφ t) (hg : HasDerivAt g dg t)
    (hχ : HasDerivAt χ dχ (g t))
    (eqn : (fun s => φ s + c + χ (g s)) =ᶠ[𝓝 t] fun _ => 0) :
    dφ + dχ * dg = 0 := by
  have d := (hφ.add_const c).add (hχ.comp t hg)
  apply zero_of_constant_germ d
  exact eqn

/-- At a regular point of a polynomial graph with an additive chart, the ratio
of partial derivatives separates into the one-variable coordinate derivatives. -/
theorem regular_chart_ratio (F : Poly) {φ ψ χ : ℂ → ℂ} {g : ℂ → ℂ → ℂ}
    {x y gx gy dφ dψ dχ : ℂ}
    (hx : HasDerivAt (fun s => g s y) gx x)
    (hy : HasDerivAt (fun t => g x t) gy y)
    (hφ : HasDerivAt φ dφ x) (hψ : HasDerivAt ψ dψ y)
    (hχ : HasDerivAt χ dχ (g x y))
    (fx : (fun s => atPoint F s y (g s y)) =ᶠ[𝓝 x] fun _ => 0)
    (fy : (fun t => atPoint F x t (g x t)) =ᶠ[𝓝 y] fun _ => 0)
    (ax : (fun s => φ s + ψ y + χ (g s y)) =ᶠ[𝓝 x] fun _ => 0)
    (ay : (fun t => φ x + ψ t + χ (g x t)) =ᶠ[𝓝 y] fun _ => 0)
    (hY : atPoint (pderiv 1 F) x y (g x y) ≠ 0) (hψ0 : dψ ≠ 0) :
    atPoint (pderiv 0 F) x y (g x y) / atPoint (pderiv 1 F) x y (g x y) = dφ / dψ := by
  have dx := zero_of_constant_germ (path_x F hx) fx
  have dy := zero_of_constant_germ (path_y F hy) fy
  have au := add_coord hφ hx hχ ax
  have av := add_coord hψ hy hχ (c := φ x) (by simpa only [add_comm (φ x)] using ay)
  apply (div_eq_div_iff hY hψ0).2
  linear_combination dψ * dx - dφ * dy -
    atPoint (pderiv 2 F) x y (g x y) * gx * av +
    atPoint (pderiv 2 F) x y (g x y) * gy * au

#print axioms regular_chart_ratio
end
end AdditiveChart
