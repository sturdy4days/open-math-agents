import QuinticGeometry
import QuinticCount

/-! Relate the irreducible complex surface to real graph lines on its diagonal Cartesian grid. -/
namespace QuinticGrid
open MvPolynomial QuinticTop

noncomputable section

theorem complex_evaluation (u v x y z : ℝ) :
    eval ![(x : ℂ),y,z] (quinticSurface u v) = (QuinticCount.cubic u v x y z : ℂ) := by
  simp [quinticSurface, CompleteCubic.H, QuinticCount.cubic]
  ring

/-- All ordered grid zeros, with coordinate coincidences allowed. -/
def gridZeros (A : Finset ℝ) (u v : ℝ) : Finset (Fin 3 → A) :=
  Finset.univ.filter fun t =>
    eval ![((t 0 : ℝ) : ℂ),((t 1 : ℝ) : ℂ),((t 2 : ℝ) : ℂ)] (quinticSurface u v) = 0

theorem gridZeros_eq (A : Finset ℝ) (u v : ℝ) :
    gridZeros A u v = QuinticCount.zeros A u v := by
  ext t
  simp [gridZeros, QuinticCount.zeros, complex_evaluation]

/-- The single irreducible complex polynomial for which we prove nondivisibility
also bounds the counts of real four- and five-point graph lines. -/
theorem certificate (A : Finset ℝ) (u v : ℝ) :
    Irreducible (quinticSurface u v) ∧
    (∀ i : Fin 3, pderiv i (quinticSurface u v) ≠ 0) ∧
    (¬quinticSurface u v ∣ numerator (quinticSurface u v)) ∧
    24*(QuinticCount.linesOfSize A u v 4).card + 60*(QuinticCount.linesOfSize A u v 5).card
      ≤ (gridZeros A u v).card := by
  obtain ⟨hirr,hpartial,hobs⟩ := quintic_geometry (u : ℂ) (v : ℂ)
  exact ⟨hirr,hpartial,hobs,by rw [gridZeros_eq]; exact QuinticCount.weighted_count A u v⟩

#print axioms certificate
end
end QuinticGrid
