import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-! # Cropping a set with a prescribed member to a window of radius 58

After translating the chosen member to zero, any symmetric pair of radius at
least 55 confines all but at most three sites to the central 117-site window.
The assumptions of the final theorem are finite enumeration statements.
-/
namespace FivePointed
open Finset
open scoped Classical

def window (A : Finset ℤ) : Finset ℤ := A.filter fun x => -58 ≤ x ∧ x ≤ 58
def pointedCore (A : Finset ℤ) : Finset ℤ := A.filter fun x => -x ∈ A
def diameterAtMost116 (A : Finset ℤ) : Prop := ∀ x ∈ A, ∀ y ∈ A, x - y ≤ 116
def Free (A : Finset ℤ) : Prop := ∀ a d : ℤ, 0 < d → ¬ ∀ j ∈ range 5, a + (j:ℤ)*d ∈ A

theorem core_odd {A : Finset ℤ} (h0 : 0 ∈ A) : Odd (pointedCore A).card := by
  classical
  let P := (pointedCore A).filter fun x => 0 < x
  let M := P.image fun x => -x
  have image_mem {x : ℤ} : x ∈ M ↔ 0 > x ∧ x ∈ pointedCore A := by
    simp only [M, P, pointedCore, mem_image, mem_filter]
    constructor
    · rintro ⟨y, ⟨⟨hy, hny⟩, hpos⟩, rfl⟩
      simpa using And.intro (by omega : 0 > -y) (And.intro hny hy)
    · rintro ⟨hx, ha, hna⟩
      exact ⟨-x, ⟨⟨hna, by simpa using ha⟩, by omega⟩, by simp⟩
  have union : pointedCore A = insert 0 (P ∪ M) := by
    ext x
    simp only [mem_insert, mem_union, image_mem, P, mem_filter]
    constructor
    · intro hx
      rcases lt_trichotomy x 0 with hn | hz | hp
      · exact Or.inr (Or.inr ⟨hn,hx⟩)
      · exact Or.inl hz
      · exact Or.inr (Or.inl ⟨hx,hp⟩)
    · rintro (rfl | ⟨hx, _⟩ | ⟨_,hx⟩)
      · simpa [pointedCore] using h0
      · exact hx
      · exact hx
  have hdis : Disjoint P M := by
    apply disjoint_left.mpr
    intro x hx hm
    have hp := (mem_filter.mp hx).2
    have hn := (image_mem.mp hm).1
    omega
  have hz : (0:ℤ) ∉ P ∪ M := by
    simp [P, image_mem]
  have heq : M.card = P.card := card_image_of_injective _ (fun a b h => neg_injective h)
  rw [union, card_insert_of_notMem hz, card_union_of_disjoint hdis, heq]
  exact ⟨P.card, by omega⟩

theorem crop_core {A : Finset ℤ} (hd : diameterAtMost116 A) :
    pointedCore (window A) = pointedCore A := by
  ext x
  simp only [pointedCore, window, mem_filter]
  constructor
  · rintro ⟨⟨hx, _⟩, hnx, _⟩
    exact ⟨hx, hnx⟩
  · rintro ⟨hx, hnx⟩
    have h₁ := hd x hx (-x) hnx
    have h₂ := hd (-x) hnx x hx
    exact ⟨⟨hx, by omega, by omega⟩, hnx, by omega, by omega⟩

theorem crop_free {A : Finset ℤ} (ha : Free A) : Free (window A) := by
  intro a d hd h
  apply ha a d hd
  intro j hj
  exact (mem_filter.mp (h j hj)).1

theorem large_radius_crop {A : Finset ℤ} {r : ℤ}
    (hd : diameterAtMost116 A) (hr : 55 ≤ r) (hpos : r ∈ A) (hneg : -r ∈ A) :
    A.card ≤ (window A).card + 3 := by
  classical
  have sides : (∀ x ∈ A, -58 ≤ x) ∨ (∀ x ∈ A, x ≤ 58) := by
    by_cases h : ∀ x ∈ A, -58 ≤ x
    · exact Or.inl h
    · push Not at h
      obtain ⟨x, hx, hsmall⟩ := h
      exact Or.inr (fun y hy => by have := hd y hy x hx; omega)
  have bound : (A \ window A).card ≤ 3 := by
    rcases sides with right | left
    · have sub : A \ window A ⊆ Icc (59 : ℤ) 61 := by
        intro x hx
        obtain ⟨ha, hw⟩ := mem_sdiff.mp hx
        have lo := right x ha
        have hi := hd x ha (-r) hneg
        have : ¬ (-58 ≤ x ∧ x ≤ 58) := fun hh => hw (mem_filter.mpr ⟨ha,hh⟩)
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      exact (card_le_card sub).trans (by decide)
    · have sub : A \ window A ⊆ Icc (-61 : ℤ) (-59) := by
        intro x hx
        obtain ⟨ha, hw⟩ := mem_sdiff.mp hx
        have hi := left x ha
        have lo := hd r hpos x ha
        have : ¬ (-58 ≤ x ∧ x ≤ 58) := fun hh => hw (mem_filter.mpr ⟨ha,hh⟩)
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      exact (card_le_card sub).trans (by decide)
  have inside : window A ⊆ A := filter_subset _ _
  have decomposition := card_sdiff_add_card_eq_card inside
  omega

/-- The first hypothesis is checked on core radii at most 54; the second is
the compatible-extension bound on the ordinary 117-site centred interval. -/
theorem every_member {A : Finset ℤ} (hd : diameterAtMost116 A) (h0 : 0 ∈ A)
    (h69 : A.card = 69) (free : Free A)
    (small : ∀ B : Finset ℤ, diameterAtMost116 B → 0 ∈ B → Free B → B.card = 69 →
      (∀ r : ℤ, r ∈ B → -r ∈ B → r ≤ 54) → (pointedCore B).card ≤ 53)
    (central : ∀ B : Finset ℤ, B ⊆ Icc (-58 : ℤ) 58 → 0 ∈ B → Free B →
      55 ≤ (pointedCore B).card → B.card ≤ 65) :
    16 ≤ A.card - (pointedCore A).card := by
  by_cases smallR : ∀ r : ℤ, r ∈ A → -r ∈ A → r ≤ 54
  · have := small A hd h0 free h69 smallR
    omega
  · push Not at smallR
    obtain ⟨r, hp, hn, hr⟩ := smallR
    have cut := large_radius_crop hd (by omega : 55 ≤ r) hp hn
    by_contra! h
    obtain ⟨k, hk⟩ := core_odd h0
    have hc : 55 ≤ (pointedCore (window A)).card := by rw [crop_core hd]; omega
    have sub : window A ⊆ Icc (-58 : ℤ) 58 := fun _ hx => mem_Icc.mpr (mem_filter.mp hx).2
    have zero : 0 ∈ window A := mem_filter.mpr ⟨h0, by decide⟩
    have cap := central (window A) sub zero (crop_free free) hc
    omega

end FivePointed
