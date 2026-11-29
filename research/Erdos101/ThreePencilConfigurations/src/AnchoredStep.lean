import PairLineBlocking
import ExtendCenter

/-!
# Extending prescribed centers in general position

The fixed fourth center of #47512 precedes this construction. The unordered
root averaging and radial thinning in #70416 extract free centers from dense
triangle data. Here the starting centers and their common neighbor set are
prescribed; the new center and all surviving neighbors avoid the relevant secants.
-/

open Finset EuclideanGeometry
open scoped Classical

namespace OMA.Erdos101Pencils

theorem general_position_insert {B : Finset ℝ²} {q : ℝ²}
    (gp : NonCollinearFor 3 (B : Set ℝ²)) (off : ¬ onCenterPair B q) :
    NonCollinearFor 3 (↑(insert q B) : Set ℝ²) := by
  classical
  intro V hs vf three col
  by_cases sub : V ⊆ (B : Set ℝ²)
  · exact gp V sub vf three col
  obtain ⟨x,hx,hb⟩ := Set.not_subset.mp sub
  have eq := (mem_insert.mp (hs hx)).resolve_right hb
  subst x
  have qv : q ∈ vf.toFinset := vf.mem_toFinset.mpr hx
  have card : vf.toFinset.card = 3 := (Set.ncard_eq_toFinset_card V vf).symm.trans three
  have pair_card : (vf.toFinset.erase q).card = 2 := by rw [card_erase_of_mem qv,card]
  obtain ⟨a,b,ne,ab⟩ := card_eq_two.mp pair_card
  have asub : ∀ u ∈ vf.toFinset.erase q, u ∈ B ∧ u ∈ V := by
    intro u hm
    obtain ⟨uq,m⟩ := mem_erase.mp hm
    have v := vf.mem_toFinset.mp m
    exact ⟨(mem_insert.mp (hs v)).resolve_left uq,v⟩
  have am := asub a (ab ▸ mem_insert_self ..)
  have bm := asub b (ab ▸ (by simp))
  exact off ⟨a,am.1,b,bm.1,ne,col.mem_affineSpan_of_mem_of_ne am.2 bm.2 hx ne⟩

def rich (S : Finset ℝ²) (p q : ℝ²) : Prop :=
  p ≠ q ∧ line[ℝ,q,p] ∈ linesWithPointsFor 4 (S : Set ℝ²)

theorem anchored_step {S B W : Finset ℝ²} (BS : B ⊆ S) (WS : W ⊆ S \ B)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (gp : NonCollinearFor 3 (B : Set ℝ²))
    (old : ∀ p ∈ W, ¬onCenterPair B p) (edges : ∀ p ∈ W, ∀ b ∈ B, rich S p b)
    (k : ℕ) (large : B.card + 2 * B.card.choose 2 < k) (neW : W.Nonempty)
    (deg : ∀ p ∈ W, k ≤ (S.filter (rich S p)).card) :
    ∃ q ∈ S, q ∉ B ∧ ¬onCenterPair B q ∧ NonCollinearFor 3 (↑(insert q B) : Set ℝ²) ∧
      ∃ V ⊆ W, V ⊆ S \ insert q B ∧
        (∀ p ∈ V, ¬onCenterPair (insert q B) p) ∧ (∀ p ∈ V, ∀ b ∈ insert q B, rich S p b) ∧
        (k - (B.card + 2*B.card.choose 2))*W.card ≤ S.card*(V.card+2*B.card) := by
  classical
  let F := B ∪ ((S \ B).filter (onCenterPair B))
  have fc : F.card ≤ B.card + 2*B.card.choose 2 :=
    (card_union_le ..).trans (Nat.add_le_add_left (pair_blocked_outside_card (by rfl) BS cap) _)
  obtain ⟨q,hq,count⟩ :=
    PencilExtension.next_center W S F (rich S) k neW (by omega) deg
  have qpair : q ∈ S ∧ q ∉ F := by simpa only [mem_sdiff] using hq
  obtain ⟨qs,qf⟩ := qpair
  have qb : q ∉ B := fun h => qf (mem_union_left _ h)
  have qoff : ¬onCenterPair B q := fun h =>
    qf (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨qs,qb⟩,h⟩))
  let N := W.filter (fun p => rich S p q)
  let V := N.filter (fun p => ¬onCenterPair (insert q B) p)
  have nm {p : ℝ²} (h : p ∈ N) : p ∈ W ∧ rich S p q := mem_filter.mp h
  have ns : N ⊆ S \ insert q B := by
    intro p hp
    obtain ⟨pw,edge⟩ := nm hp
    obtain ⟨ps,pb⟩ := mem_sdiff.mp (WS pw)
    exact mem_sdiff.mpr ⟨ps, by simpa only [mem_insert,not_or] using And.intro edge.1 pb⟩
  have vs : V ⊆ N := filter_subset .. 
  have prune : N.card ≤ V.card + 2*B.card :=
    prune_insert_outside ns BS qs qb cap (fun p hp => old p (nm hp).1)
  refine ⟨q,qs,qb,qoff,general_position_insert gp qoff,V,vs.trans (filter_subset ..),vs.trans ns,
    (fun _ hp => (mem_filter.mp hp).2),?_,?_⟩
  · intro p hp b hb
    obtain ⟨pw,pq⟩ := nm (vs hp)
    exact (mem_insert.mp hb).elim (fun h => h ▸ pq) (edges p pw b)
  · calc
      _ ≤ (k-F.card)*W.card := Nat.mul_le_mul_right _ (Nat.sub_le_sub_left fc k)
      _ ≤ S.card*N.card := count
      _ ≤ _ := Nat.mul_le_mul_left _ prune

end OMA.Erdos101Pencils

#print axioms OMA.Erdos101Pencils.anchored_step
