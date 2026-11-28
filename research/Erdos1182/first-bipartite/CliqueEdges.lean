import BipartiteLower
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-! A single blue ten-clique forces fifty crossing edges. Equality forces bipartiteness. -/
namespace FirstBipartite
open Finset SimpleGraph
variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

theorem crossing (n : Fintype.card α = 20) (S : Finset α) (card : S.card = 10)
    (free : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) (avoid : ¬ Target ⊑ Gᶜ) :
    50 ≤ (G.between (Sᶜ : Finset α) S).edgeFinset.card := by
  let H := G.between (Sᶜ : Finset α) S
  have bip : H.IsBipartiteWith (Sᶜ : Finset α) S := between_isBipartiteWith (by rw [coe_compl]; exact disjoint_compl_left)
  have eq (v : α) (hv : v ∈ Sᶜ) : H.neighborFinset v = S ∩ G.neighborFinset v := by
    ext u
    simp only [H, mem_neighborFinset, between_adj, mem_inter, mem_coe, hv, true_and,
      mem_compl.mp hv, false_and, or_false]
    exact and_comm
  have hdeg (v : α) (hv : v ∈ Sᶜ) : 5 ≤ H.degree v := by
    rw [← H.card_neighborFinset_eq_degree, eq v hv]
    exact edges_to_clique G S card free avoid v (mem_compl.mp hv)
  have cs : Sᶜ.card = 10 := by simp [card_compl,n,card]
  calc 50 = ∑ _v ∈ Sᶜ, (5 : Nat) := by simp [cs]
       _ ≤ ∑ v ∈ Sᶜ, H.degree v := sum_le_sum hdeg
       _ = _ := isBipartiteWith_sum_degrees_eq_card_edges bip

theorem equality_bipartite (n : Fintype.card α = 20) (S : Finset α) (card : S.card = 10)
    (free : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) (avoid : ¬ Target ⊑ Gᶜ)
    (max : G.edgeFinset.card ≤ 50) : G.IsBipartite := by
  let H := G.between (Sᶜ : Finset α) S
  have bound := crossing G n S card free avoid
  have sub : H ≤ G := between_le
  have eq : H.edgeFinset = G.edgeFinset := Finset.eq_of_subset_of_card_le (edgeFinset_mono sub) (max.trans bound)
  have rev : G ≤ H := edgeFinset_subset_edgeFinset.mp eq.ge
  rw [show G=H from le_antisymm rev sub]
  exact between_isBipartite (by rw [coe_compl]; exact disjoint_compl_left)
end FirstBipartite
#print axioms FirstBipartite.crossing
#print axioms FirstBipartite.equality_bipartite
