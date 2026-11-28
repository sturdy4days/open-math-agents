import ChartCertificate
import Mathlib.Tactic

/-! Lift the chart certificate of contributor 596050 (desk note 223582, following Jipatsu's quintic-graph approach) to the exclusion of any affine plane in the surface. -/
namespace QuinticPlane
open Erdos101QuinticAudit

variable {K : Type*} [Field K] [CharZero K]

theorem no_graph_plane (a b u v w : K) :
    ¬ ∀ x y : K, F a b x y (u*x+v*y+w) = 0 := by
  intro vanish
  have homogeneous (x y : K) : H x y (u*x+v*y) = 0 := by
    have h0 := vanish 0 0
    have h1 := vanish x y
    have h2 := vanish (2*x) (2*y)
    have h3 := vanish (3*x) (3*y)
    unfold F H at h0 h1 h2 h3
    unfold H
    apply (mul_eq_zero.mp _).resolve_left (by norm_num : (6:K) ≠ 0)
    linear_combination h3 - 3*h2 + 3*h1 - h0
  have coeffs (x y : K) := homogeneous x y
  simp_rw [chart_expansion] at coeffs
  have ru : R u=0 := by simpa using coeffs 1 0
  have rv : R v=0 := by simpa using coeffs 0 1
  have pos := coeffs 1 1
  have neg := coeffs 1 (-1)
  rw [ru,rv] at pos neg
  have bb : B u v=0 := by linear_combination (pos-neg)/2
  exact no_chart_roots u v ⟨ru,rv,bb⟩

theorem swap_xz (a b x y z : K) : F a b x y z = F a b z y x := by unfold F H; ring
theorem swap_yz (a b x y z : K) : F a b x y z = F a b x z y := by unfold F H; ring

theorem no_affine_plane (a b A B C D : K) (nz : A≠0 ∨ B≠0 ∨ C≠0) :
    ¬ (∀ x y z : K, A*x+B*y+C*z+D=0 → F a b x y z=0) := by
  intro vanish
  rcases nz with a0|b0|c0
  · apply no_graph_plane a b (-C/A) (-B/A) (-D/A)
    intro x y
    rw [swap_xz]
    apply vanish
    field_simp; ring
  · apply no_graph_plane a b (-A/B) (-C/B) (-D/B)
    intro x y
    rw [swap_yz]
    apply vanish
    field_simp; ring
  · apply no_graph_plane a b (-A/C) (-B/C) (-D/C)
    intro x y
    apply vanish
    field_simp; ring

#print axioms no_affine_plane
end QuinticPlane
