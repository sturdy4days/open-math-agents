import Mathlib

/-! Disjoint neighborhoods for three pencil partitions with at most three
points per part. Distances are measured on the ambient set, including
points outside the distinguished subset. -/

namespace PencilPacking
open Finset
open scoped Classical

variable {α β : Type*}

noncomputable def patch (X : Finset α) (f : Fin 3 → α → β) (p : α) : Finset α :=
  X.filter (fun x => ∃ i, f i x = f i p)

/-- A sufficient condition for two points to compete for the same companion
is captured by a ball of at most 31 points in the ambient set. -/
theorem closed_ball (X : Finset α) (f : Fin 3 → α → β)
    (fiber : ∀ i p, p ∈ X → (X.filter (fun x => f i x = f i p)).card ≤ 3) :
    ∃ B : α → Finset α, (∀ p∈X, (B p).card ≤ 31) ∧
      ∀ p∈X, ∀ r∈X, ¬Disjoint (patch X f p) (patch X f r) → r ∈ B p := by
  classical
  let N (i : Fin 3) (p : α) := (X.filter (fun x => f i x = f i p)).erase p
  have nmem {i : Fin 3} {p x : α} : x ∈ N i p ↔ x ≠ p ∧ x ∈ X ∧ f i x = f i p := by
    simp [N]
  have cap (i : Fin 3) (p : α) (hp : p ∈ X) : (N i p).card ≤ 2 := by
    have e : p ∈ X.filter (fun x => f i x = f i p) := mem_filter.mpr ⟨hp,rfl⟩
    have a := card_erase_add_one e
    have b := fiber i p hp
    change ((X.filter (fun x => f i x = f i p)).erase p).card ≤ 2
    omega
  let second (i : Fin 3) (x : α) := (univ.erase i).biUnion (fun j => N j x)
  have secondCap (i : Fin 3) (x : α) (hx : x∈X) : (second i x).card ≤ 4 := calc
    _ ≤ ∑ j ∈ univ.erase i, (N j x).card := card_biUnion_le
    _ ≤ ∑ _j ∈ univ.erase i, 2 := sum_le_sum (fun j _ => cap j x hx)
    _ = 4 := by simp
  let arm (p : α) (i : Fin 3) := (N i p) ∪ (N i p).biUnion (second i)
  have armCap (p : α) (hp : p∈X) (i : Fin 3) : (arm p i).card ≤ 10 := by
    have a := cap i p hp
    have b : ((N i p).biUnion (second i)).card ≤ (N i p).card * 4 := calc
      _ ≤ ∑ x ∈ N i p, (second i x).card := card_biUnion_le
      _ ≤ ∑ _x ∈ N i p, 4 := sum_le_sum (fun x hx => secondCap i x (nmem.mp hx).2.1)
      _ = _ := by simp
    have c := card_union_le (N i p) ((N i p).biUnion (second i))
    change ((N i p) ∪ (N i p).biUnion (second i)).card ≤ 10
    omega
  let B (p : α) := insert p (univ.biUnion (arm p))
  refine ⟨B, ?_, ?_⟩
  · intro p hp
    have b : (univ.biUnion (arm p)).card ≤ 30 := calc
      _ ≤ ∑ i, (arm p i).card := card_biUnion_le
      _ ≤ ∑ _i : Fin 3, 10 := sum_le_sum (fun i _ => armCap p hp i)
      _ = 30 := by simp
    exact (card_insert_le p _).trans (by omega)
  · intro p hp r hr overlap
    by_cases same : r=p
    · exact same ▸ mem_insert_self ..
    obtain ⟨x,hxp,hxr⟩ := not_disjoint_iff.mp overlap
    obtain ⟨hx,i,hi⟩ := mem_filter.mp hxp
    obtain ⟨_,j,hj⟩ := mem_filter.mp hxr
    have direct (k : Fin 3) (h : f k r = f k p) : r∈B p :=
      mem_insert_of_mem (mem_biUnion.mpr ⟨k,mem_univ _,mem_union_left _ (nmem.mpr ⟨same,hr,h⟩)⟩)
    by_cases xp : x=p
    · exact direct j (hj.symm.trans (congrArg (f j) xp))
    by_cases xr : x=r
    · exact direct i ((congrArg (f i) xr.symm).trans hi)
    by_cases ji : j=i
    · subst j
      exact direct i (hj.symm.trans hi)
    have xmem : x∈N i p := nmem.mpr ⟨xp,hx,hi⟩
    have rmem : r∈N j x := nmem.mpr ⟨Ne.symm xr,hr,hj.symm⟩
    have rs : r∈second i x := mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨ji,mem_univ _⟩,rmem⟩
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,mem_union_right _
      (mem_biUnion.mpr ⟨x,xmem,rs⟩)⟩)

/-- At least one point out of every 31 can retain its entire three-part
neighborhood disjoint from every other selected neighborhood. -/
theorem disjoint_patches {X W : Finset α} (sub : W ⊆ X) (f : Fin 3 → α → β)
    (fiber : ∀ i p, p ∈ X → (X.filter (fun x => f i x = f i p)).card ≤ 3) :
    ∃ U ⊆ W, (U : Set α).PairwiseDisjoint (patch X f) ∧ W.card ≤ 31*U.card := by
  classical
  obtain ⟨B,size,neighbor⟩ := closed_ball X f fiber
  let candidates : Finset (Finset α) := W.powerset.filter (fun U : Finset α => (U : Set α).PairwiseDisjoint (patch X f))
  have nonempty : candidates.Nonempty := ⟨∅,by simp [candidates]⟩
  obtain ⟨U,hU,best⟩ := exists_max_image candidates card nonempty
  obtain ⟨uSub,dis⟩ := mem_filter.mp hU
  have uw : U⊆W := mem_powerset.mp uSub
  refine ⟨U, uw, dis, ?_⟩
  have cover : W ⊆ U.biUnion B := by
    intro p hp
    by_contra fail
    have sep (r : α) (hr : r∈U) : Disjoint (patch X f r) (patch X f p) := by
      by_contra bad
      exact fail (mem_biUnion.mpr ⟨r,hr,neighbor r (sub (uw hr)) p (sub hp) bad⟩)
    have pp : p ∈ patch X f p := mem_filter.mpr ⟨sub hp,0,rfl⟩
    have out : p ∉ U := fun h => (disjoint_left.mp (sep p h)) pp pp
    have enlarged : (insert p U : Finset α) ∈ candidates := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hp uw),?_⟩
      rw [coe_insert, Set.pairwiseDisjoint_insert]
      exact ⟨dis, fun r hr _ => (sep r hr).symm⟩
    have noGrow := best (insert p U) enlarged
    rw [card_insert_of_notMem out] at noGrow
    omega
  calc
    W.card ≤ (U.biUnion B).card := card_le_card cover
    _ ≤ ∑ p∈U,(B p).card := card_biUnion_le
    _ ≤ ∑ _p∈U,31 := sum_le_sum (fun p hp => size p (sub (uw hp)))
    _ = 31 * U.card := by simp [Nat.mul_comm]

#print axioms disjoint_patches
end PencilPacking
