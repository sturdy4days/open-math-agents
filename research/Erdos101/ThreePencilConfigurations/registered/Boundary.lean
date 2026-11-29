import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3
import ThreeAnchors

/-!
# Extending the three prescribed centers of Erdős 101, reduction #41675

The block of hypotheses from `∀ S W` through the three fiber bounds is
copied verbatim from #41675 H2. The result applies the checked anchored
iteration, with no use of the nine additional pencil assumptions.
For related results see #47512 (fourth hub), #52917 (@SulkBash, radial
degree at least three times the line count), and #70416 (free centers).
-/

open EuclideanGeometry
open scoped Classical

namespace OMA.Erdos101Pencils

theorem registered_geometry (t : ℕ) :
  ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
    ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W.card →
      ∀ q1 q2 q3 : ℝ², q1 ∈ S → q2 ∈ S → q3 ∈ S →
        ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
        (∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
          line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        let P1 := W.image (fun p => line[ℝ, q1, p])
        let P2 := W.image (fun p => line[ℝ, q2, p])
        let P3 := W.image (fun p => line[ℝ, q3, p])
        Disjoint P1 P2 → Disjoint P2 P3 → Disjoint P3 P1 →
        η * S.card ≤ P1.card → η * S.card ≤ P2.card → η * S.card ≤ P3.card →
        (∀ L ∈ P1, (W.filter (fun p => line[ℝ, q1, p] = L)).card ≤ 3) →
        (∀ L ∈ P2, (W.filter (fun p => line[ℝ, q2, p] = L)).card ≤ 3) →
        (∀ L ∈ P3, (W.filter (fun p => line[ℝ, q3, p] = L)).card ≤ 3) →
        ∃ C ⊆ S, ({q1,q2,q3} : Finset ℝ²) ⊆ C ∧ C.card = 3+t ∧
          NonCollinearFor 3 (C : Set ℝ²) ∧ ∃ V ⊆ W, V ⊆ S \ C ∧
            (∀ p ∈ V, ¬ ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ p ∈ line[ℝ,a,b]) ∧
            (∀ p ∈ V, ∀ q ∈ C, p ≠ q ∧ line[ℝ,q,p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
            ρ * S.card ≤ V.card := by
  intro η pos
  obtain ⟨ρ, hr, N, extend⟩ := from_three η pos t
  refine ⟨ρ, hr, N, ?_⟩
  intro S W size sub cap dense q1 q2 q3 h1 h2 h3 triangle sides stars
  dsimp only
  intro _ _ _ _ _ _ _ _ _
  exact extend S W size sub cap dense q1 q2 q3 h1 h2 h3 triangle sides stars

end OMA.Erdos101Pencils

#print axioms OMA.Erdos101Pencils.registered_geometry
