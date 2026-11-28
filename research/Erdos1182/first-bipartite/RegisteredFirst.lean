import BipartiteExtremum
import RangeBase

/-! The definitions agree with the first matrix of the registered order-eleven Ramsey row. -/
namespace FirstBipartite
open SimpleGraph

theorem target_registered : Target = BBHRange.template 11 158495020111019088292975255562 := by
  ext x y
  rfl

theorem registered_avoidance :
    ¬ BBHRange.template 11 158495020111019088292975255562 ⊑ witnessᶜ := by
  rw [← target_registered]
  exact avoidance

theorem registered_at_least_fifty {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (n : Fintype.card α = 20)
    (S : Finset α) (card : S.card = 10) (free : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (avoid : ¬ BBHRange.template 11 158495020111019088292975255562 ⊑ Gᶜ) :
    50 ≤ G.edgeFinset.card := by
  rw [← target_registered] at avoid
  exact (crossing G n S card free avoid).trans (Finset.card_le_card (edgeFinset_mono between_le))
end FirstBipartite
#print axioms FirstBipartite.registered_avoidance
#print axioms FirstBipartite.registered_at_least_fifty
