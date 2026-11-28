import Surface
import AffineForm

namespace QuinticSurface
open MvPolynomial

theorem no_linear_factor (a b : ℂ) {p : Ternary} (d : p.totalDegree = 1) :
    ¬ p ∣ surface a b := by
  rintro ⟨q,h⟩
  obtain ⟨A,B,C,D,nz,rep⟩ := QuinticAffine.affine_of_totalDegree_one p d
  apply QuinticPlane.no_affine_plane a b A B C D nz
  intro x y z eq
  rw [← eval_surface, h, map_mul, rep x y z, eq, zero_mul]

private theorem unit_of_degree_zero {p : Ternary} (nonzero : p ≠ 0)
    (d : p.totalDegree = 0) : IsUnit p := by
  obtain ⟨c,eq⟩ : ∃ c : ℂ, p = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.mp d⟩
  have hc : c ≠ 0 := by
    intro hz
    exact nonzero (by simp [eq,hz])
  rw [eq]
  exact (isUnit_iff_ne_zero.mpr hc).map C

/-- The normalized quintic's ternary incidence cubic is irreducible for every parameter pair. -/
theorem irreducible_surface (a b : ℂ) : Irreducible (surface a b) := by
  have positive : (surface a b).totalDegree ≠ 0 :=
    fun h => surface_ne_constant a b _ (totalDegree_eq_zero_iff_eq_C.mp h)
  have nonzero : surface a b ≠ 0 := by
    intro h
    exact positive (by simp [h])
  refine ⟨fun u => positive (isUnit_iff_totalDegree_of_isReduced.mp u).2, ?_⟩
  intro p q eq
  have p0 : p ≠ 0 := fun h => nonzero (by simp [eq,h])
  have q0 : q ≠ 0 := fun h => nonzero (by simp [eq,h])
  by_cases h : p.totalDegree=0
  · exact Or.inl (unit_of_degree_zero p0 h)
  by_cases k : q.totalDegree=0
  · exact Or.inr (unit_of_degree_zero q0 k)
  have d := degree_le a b
  rw [eq,totalDegree_mul_of_isDomain p0 q0] at d
  obtain hp|hq : p.totalDegree=1 ∨ q.totalDegree=1 := by omega
  · exact (no_linear_factor a b hp ⟨q,eq⟩).elim
  · exact (no_linear_factor a b hq ⟨p,eq.trans (mul_comm ..)⟩).elim

#print axioms irreducible_surface
end QuinticSurface
