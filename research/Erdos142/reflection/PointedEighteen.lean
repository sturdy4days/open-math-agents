import PointedReduction

/-! # Reduction of the 25-pair bound to finite 53-point cores

The origin is an arbitrary distinguished member. The finite checks exclude
a core of size 53 either below a radius cutoff or at each larger radius.
-/
namespace FivePointed
open Finset
open scoped Classical

def largestComplete (A : Finset ℤ) (r : ℤ) : Prop :=
  r ∈ A ∧ -r ∈ A ∧ ∀ s ∈ A, -s ∈ A → s ≤ r

theorem largest_exists {A : Finset ℤ} (h0 : 0 ∈ A) (hd : diameterAtMost116 A) :
    ∃ r : ℤ, 0 ≤ r ∧ r ≤ 58 ∧ largestComplete A r := by
  have hz : (0:ℤ) ∈ pointedCore A := mem_filter.mpr ⟨h0,by simpa using h0⟩
  have ne := nonempty_iff_ne_empty.mp (show (pointedCore A).Nonempty from ⟨0,hz⟩)
  let r := (pointedCore A).max' (nonempty_iff_ne_empty.mpr ne)
  have hm : r ∈ pointedCore A := max'_mem _ _
  obtain ⟨hp,hn⟩ := mem_filter.mp hm
  have top (s : ℤ) (hs : s ∈ pointedCore A) : s ≤ r := le_max' _ _ hs
  have hi := hd r hp (-r) hn
  exact ⟨r, top 0 hz, by omega, hp,hn,fun s hs hneg => top s (mem_filter.mpr ⟨hs,hneg⟩)⟩

theorem every_member_eighteen {A : Finset ℤ} (h0 : 0 ∈ A) (h69 : A.card=69)
    (hd : diameterAtMost116 A) (sixteen : 16 ≤ A.card - (pointedCore A).card)
    (small : (∀ s ∈ A, -s ∈ A → s ≤ 55) → (pointedCore A).card ≠ 53)
    (large : ∀ r : ℤ, 56 ≤ r → r ≤ 58 → largestComplete A r → (pointedCore A).card ≠ 53) :
    18 ≤ (A.filter fun x => -x ∉ A).card := by
  obtain ⟨r,_,hi,top⟩ := largest_exists h0 hd
  have h53 : (pointedCore A).card ≠ 53 := by
    by_cases h : r ≤ 55
    · exact small (fun s hs hneg => (top.2.2 _ hs hneg).trans h)
    · exact large r (by omega) hi top
  obtain ⟨k,hk⟩ := core_odd h0
  have split : (pointedCore A).card + (A.filter fun x => -x ∉ A).card = A.card :=
    card_filter_add_card_filter_not (fun x => -x ∈ A)
  omega

end FivePointed
