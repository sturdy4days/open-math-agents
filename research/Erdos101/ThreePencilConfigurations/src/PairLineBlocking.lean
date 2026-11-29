import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3

/-!
# Blocking points on center secants

The one-line bound outside two anchors and the collinearity of their line
come from the registered reduction R2.H1.R1.H1.R3. Taking unions over
unordered pairs avoids double counting the orientations of a secant.
-/

open Finset EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3
namespace OMA.Erdos101Pencils

def onCenterPair (B : Finset ℝ²) (x : ℝ²) : Prop :=
  ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ x ∈ line[ℝ,a,b]

theorem line_cap {W S : Finset ℝ²} (WS : W ⊆ S) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (a b : ℝ²) : (W.filter (fun x => x ∈ line[ℝ,a,b])).card ≤ 4 := by
  by_contra! h
  obtain ⟨U,hs,hn⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from h)
  have hU : (U : Set ℝ²) ⊆ S := fun x hx => WS (mem_filter.mp (hs hx)).1
  have hL : (U : Set ℝ²) ⊆ line[ℝ,a,b] := fun x hx => (mem_filter.mp (hs hx)).2
  exact cap _ hU U.finite_toSet (by simpa using hn)
    (Collinear.subset hL (collinear_line_pair a b))

private theorem pair_union_bound (W B : Finset ℝ²) (c : ℕ)
    (bound : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → (W.filter (fun x => x∈line[ℝ,a,b])).card ≤ c) :
    (W.filter (onCenterPair B)).card ≤ c * B.card.choose 2 := by
  classical
  let sectionOf := fun t : Finset ℝ² => W.filter (fun x => x∈affineSpan ℝ (t : Set ℝ²))
  have sub : W.filter (onCenterPair B) ⊆ (B.powersetCard 2).biUnion sectionOf := by
    intro x hx
    obtain ⟨xw,a,ha,b,hb,ne,hl⟩ := mem_filter.mp hx
    apply mem_biUnion.mpr
    refine ⟨{a,b}, mem_powersetCard.mpr ⟨insert_subset ha (singleton_subset_iff.mpr hb), by simp [ne]⟩,?_⟩
    apply mem_filter.mpr ⟨xw,?_⟩
    simpa using hl
  have each : ∀ t ∈ B.powersetCard 2, (sectionOf t).card ≤ c := by
    intro t ht
    obtain ⟨s,h⟩ := mem_powersetCard.mp ht
    obtain ⟨a,b,nab,rfl⟩ := card_eq_two.mp h
    simpa [sectionOf] using bound a (s (mem_insert_self ..)) b (s (by simp)) nab
  calc
    _ ≤ ((B.powersetCard 2).biUnion sectionOf).card := card_le_card sub
    _ ≤ ∑ t ∈ B.powersetCard 2, (sectionOf t).card := card_biUnion_le
    _ ≤ ∑ _t ∈ B.powersetCard 2, c := sum_le_sum each
    _ = _ := by simp [Nat.mul_comm]

theorem pair_blocked_card {W B S : Finset ℝ²} (WS : W ⊆ S)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) :
    (W.filter (onCenterPair B)).card ≤ 4 * B.card.choose 2 :=
  pair_union_bound W B 4 (fun a _ b _ _ => line_cap WS cap a b)

theorem pair_blocked_outside_card {W B S : Finset ℝ²} (WS : W ⊆ S \ B) (BS : B ⊆ S)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) :
    (W.filter (onCenterPair B)).card ≤ 2 * B.card.choose 2 := by
  apply pair_union_bound
  intro a ha b hb hn
  exact (card_le_card (filter_subset_filter _ WS)).trans (off_anchor_line_card_le_two BS cap ha hb hn)

private theorem pencil_union_bound (W B : Finset ℝ²) (q : ℝ²) (c : ℕ)
    (bound : ∀ a ∈ B, (W.filter (fun x => x ∈ line[ℝ,q,a])).card ≤ c) :
    (W.filter (fun x => ∃ a ∈ B, x ∈ line[ℝ,q,a])).card ≤ c * B.card := by
  classical
  let sectionOf := fun a : ℝ² => W.filter (fun x => x∈line[ℝ,q,a])
  have sub : W.filter (fun x => ∃ a ∈ B, x∈line[ℝ,q,a]) ⊆ B.biUnion sectionOf := by
    intro x hx
    obtain ⟨xw,a,ha,hl⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨xw,hl⟩⟩
  calc
    _ ≤ (B.biUnion sectionOf).card := card_le_card sub
    _ ≤ ∑ a ∈ B, (sectionOf a).card := card_biUnion_le
    _ ≤ ∑ _a ∈ B, c := sum_le_sum bound
    _ = _ := by simp [Nat.mul_comm]

theorem prune_pencil {W S : Finset ℝ²} (WS : W ⊆ S) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (B : Finset ℝ²) (q : ℝ²) :
    W.card ≤ (W.filter (fun x => ∀ a ∈ B, x ∉ line[ℝ,q,a])).card + 4*B.card := by
  have count := pencil_union_bound W B q 4 (fun a _ => line_cap WS cap q a)
  have split := card_filter_add_card_filter_not (s:=W) (fun x => ∃ a∈B, x∈line[ℝ,q,a])
  simp only [not_exists, not_and] at split
  omega

theorem prune_pencil_outside {W B S : Finset ℝ²} {q : ℝ²} (WS : W ⊆ S \ insert q B)
    (BS : B ⊆ S) (qs : q ∈ S) (qb : q ∉ B) (cap : NonCollinearFor 5 (S : Set ℝ²)) :
    W.card ≤ (W.filter (fun x => ∀ a ∈ B, x ∉ line[ℝ,q,a])).card + 2*B.card := by
  have count := pencil_union_bound W B q 2 fun a ha =>
    (card_le_card (filter_subset_filter _ WS)).trans (off_anchor_line_card_le_two
      (insert_subset qs BS) cap (mem_insert_self ..) (mem_insert_of_mem ha) (fun e => qb (e ▸ ha)))
  have split := card_filter_add_card_filter_not (s:=W) (fun x => ∃ a∈B, x∈line[ℝ,q,a])
  simp only [not_exists, not_and] at split
  omega

/-- If the old pair-lines have already been removed, only lines from the new center can meet the survivors. -/
theorem off_pairs_after_insert {W B : Finset ℝ²} (q : ℝ²)
    (old : ∀ x ∈ W, ¬onCenterPair B x) :
    W.filter (fun x => ∀ a ∈ B, x ∉ line[ℝ,q,a]) ⊆
      W.filter (fun x => ¬onCenterPair (insert q B) x) := by
  intro x hx
  obtain ⟨xw, off⟩ := mem_filter.mp hx
  apply mem_filter.mpr ⟨xw,?_⟩
  rintro ⟨a,ha,b,hb,nab,hl⟩
  rcases mem_insert.mp ha with rfl | hA <;> rcases mem_insert.mp hb with rfl | hB
  · exact nab rfl
  · exact off b hB hl
  · exact off a hA (by simpa only [Set.pair_comm] using hl)
  · exact old x xw ⟨a,hA,b,hB,nab,hl⟩

theorem prune_insert {W B S : Finset ℝ²} (WS : W ⊆ S) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (q : ℝ²) (old : ∀ x ∈ W, ¬onCenterPair B x) :
    W.card ≤ (W.filter (fun x => ¬onCenterPair (insert q B) x)).card + 4*B.card :=
  (prune_pencil WS cap B q).trans
    (Nat.add_le_add_right (card_le_card (off_pairs_after_insert q old)) _)

theorem prune_insert_outside {W B S : Finset ℝ²} {q : ℝ²} (WS : W ⊆ S \ insert q B)
    (BS : B ⊆ S) (qs : q ∈ S) (qb : q ∉ B) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (old : ∀ x ∈ W, ¬onCenterPair B x) :
    W.card ≤ (W.filter (fun x => ¬onCenterPair (insert q B) x)).card + 2*B.card :=
  (prune_pencil_outside WS BS qs qb cap).trans
    (Nat.add_le_add_right (card_le_card (off_pairs_after_insert q old)) _)

end OMA.Erdos101Pencils
