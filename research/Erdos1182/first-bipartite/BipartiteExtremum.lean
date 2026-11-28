import BipartiteCirculant
import CliqueEdges

/-! The sharp order-twenty minimum for the specified BBH graph. -/
namespace FirstBipartite
open Finset SimpleGraph

/-- Realized red edge counts for bipartite obstructions on two labeled copies of ten vertices. -/
def attained (m : Nat) : Prop :=
  ∃ (G : SimpleGraph (Bool × Z)) (_dec : DecidableRel G.Adj) (S : Finset (Bool × Z)),
    (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) ∧
    (∀ x ∈ Sᶜ, ∀ y ∈ Sᶜ, ¬ G.Adj x y) ∧ ¬ Target ⊑ Gᶜ ∧ G.edgeFinset.card = m

theorem exact_minimum : IsLeast {m | attained m} 50 := by
  constructor
  · let S : Finset (Bool × Z) := univ.filter (fun x => x.1 = true)
    refine ⟨witness, inferInstance, S, ?_, ?_, avoidance, witness_size⟩
    · intro x hx y hy red
      exact red.1 ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    · intro x hx y hy red
      have nx : x.1 = false := by simpa [S] using hx
      have ny : y.1 = false := by simpa [S] using hy
      exact red.1 (nx.trans ny.symm)
  · rintro m ⟨G,dec,S,lf,rf,no,rfl⟩
    exact lower G (by decide) S lf rf no
/-- The same sharp minimum holds if only one independent red ten-set is known. -/
def withClique (m : Nat) : Prop :=
  ∃ (G : SimpleGraph (Bool × Z)) (_dec : DecidableRel G.Adj) (S : Finset (Bool × Z)),
    S.card = 10 ∧ (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) ∧ ¬ Target ⊑ Gᶜ ∧ G.edgeFinset.card = m

theorem exact_clique_minimum : IsLeast {m | withClique m} 50 := by
  constructor
  · let S : Finset (Bool × Z) := univ.filter (fun x => x.1 = true)
    refine ⟨witness, inferInstance, S, by decide +kernel, ?_, avoidance, witness_size⟩
    intro x hx y hy red
    exact red.1 ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  · rintro m ⟨G,dec,S,cs,lf,no,rfl⟩
    exact (crossing G (by decide) S cs lf no).trans (card_le_card (edgeFinset_mono between_le))
end FirstBipartite
#print axioms FirstBipartite.exact_minimum
#print axioms FirstBipartite.exact_clique_minimum
