import StarForests
import RegisteredFirst

/-! The ten-clique and degree cutoffs for the first registered matrix. -/
namespace FirstBipartite
open Finset SimpleGraph

theorem registered_ten_forces (G : SimpleGraph (Fin 21)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (S : Finset (Fin 21)) (size : S.card = 10)
    (blue : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    BBHRange.template 11 158495020111019088292975255562 ⊑ Gᶜ := by
  rw [←target_registered]
  exact TenClique.forced G (by decide) tri S size blue

theorem registered_degree_cut (G : SimpleGraph (Fin 21)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (avoid : ¬ BBHRange.template 11 158495020111019088292975255562 ⊑ Gᶜ) :
    ∀ x, G.degree x ≤ 9 := by
  rw [←target_registered] at avoid
  exact TenClique.degree_le_nine G (by decide) tri avoid
theorem registered_star_forest (G : SimpleGraph (Fin 21)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (sizes : List Nat) (sorted : sizes.Pairwise (· ≤ ·))
    (pos : ∀ a ∈ sizes, 1 ≤ a) (sum : sizes.sum = 12) (e : Fin 12 ↪ Fin 21)
    (red : ∀ i j, G.Adj (e i) (e j) ↔ Star.starEdge sizes i.val j.val = true) :
    BBHRange.template 11 158495020111019088292975255562 ⊑ Gᶜ := by
  rw [←target_registered]
  exact Star.forces G (by decide) tri sizes sorted pos sum e red

end FirstBipartite
#print axioms FirstBipartite.registered_ten_forces
#print axioms FirstBipartite.registered_degree_cut
#print axioms FirstBipartite.registered_star_forest
