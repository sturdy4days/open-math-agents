import Mathlib

/-! Double counting for selecting one further center of a rich-line pencil.
A fixed forbidden list removes at most one candidate neighbor per entry. -/
namespace PencilExtension
open Finset
open scoped BigOperators Classical

theorem next_center {P Q : Type*} (W : Finset P) (S F : Finset Q)
    (edge : P → Q → Prop) (k : ℕ)
    (nonempty : W.Nonempty) (enough : F.card < k)
    (degree : ∀ p ∈ W, k ≤ (S.filter (edge p)).card) :
    ∃ q ∈ S \ F, (k - F.card) * W.card ≤ S.card * (W.filter (fun p => edge p q)).card := by
  classical
  let C := S \ F
  have lower (p : P) (hp : p ∈ W) : k - F.card ≤ (C.filter (edge p)).card := by
    have cover : S.filter (edge p) ⊆ C.filter (edge p) ∪ F := by
      intro q hq
      obtain ⟨hqS, relates⟩ := mem_filter.mp hq
      by_cases hF : q∈F
      · exact mem_union_right _ hF
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hqS,hF⟩,relates⟩)
    have h := (degree p hp).trans ((card_le_card cover).trans (card_union_le _ _))
    omega
  obtain ⟨p0,hp0⟩ := nonempty
  have neC : C.Nonempty := by
    have bound := (lower p0 hp0).trans (card_filter_le _ _)
    exact card_pos.mp (by omega)
  let number (q : Q) := (W.filter (fun p => edge p q)).card
  obtain ⟨q,hq,maximal⟩ := exists_max_image C number neC
  refine ⟨q,hq,?_⟩
  calc
    (k - F.card) * W.card = ∑ _p ∈ W, (k - F.card) := by simp [Nat.mul_comm]
    _ ≤ ∑ p ∈ W, (C.filter (edge p)).card := sum_le_sum lower
    _ = ∑ s ∈ C, number s := by
      simp only [number,card_filter]
      exact sum_comm
    _ ≤ ∑ _s ∈ C, number q := sum_le_sum (fun s hs => maximal s hs)
    _ = C.card * number q := by simp
    _ ≤ S.card * number q := Nat.mul_le_mul_right _ (card_le_card sdiff_subset)

#print axioms next_center
end PencilExtension
