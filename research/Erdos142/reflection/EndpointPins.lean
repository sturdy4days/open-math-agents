import Mathlib.Data.Int.Interval
import Mathlib.Tactic

namespace FivePointed
open Finset

/-- If erasing two sites accounts for the full gap of two in the size bound,
both sites were occupied. -/
theorem both_erased_sites {A : Finset ℤ} {x y : ℤ}
    (h69 : A.card = 69) (h67 : ((A.erase x).erase y).card ≤ 67) : x ∈ A ∧ y ∈ A := by
  constructor
  · by_contra hx
    rw [erase_eq_of_notMem hx] at h67
    by_cases hy : y ∈ A
    · rw [card_erase_of_mem hy] at h67
      omega
    · rw [erase_eq_of_notMem hy] at h67
      omega
  · by_contra hy
    have hye : y ∉ A.erase x := fun h => hy (mem_of_mem_erase h)
    rw [erase_eq_of_notMem hye] at h67
    by_cases hx : x ∈ A
    · rw [card_erase_of_mem hx] at h67
      omega
    · rw [erase_eq_of_notMem hx] at h67
      omega

/-- The ordinary interval bound at length 115 pins four sites of any
69-point candidate on the standard 117 sites. -/
theorem forced_four {A : Finset ℤ} (sub : A ⊆ Icc (0:ℤ) 116) (h69 : A.card = 69)
    (cap : ∀ a : ℤ, (A.filter (fun x => a ≤ x ∧ x ≤ a + 114)).card ≤ 67) :
    0 ∈ A ∧ 1 ∈ A ∧ 115 ∈ A ∧ 116 ∈ A := by
  have left : (A.erase 0).erase 1 ⊆ A.filter (fun x => (2:ℤ) ≤ x ∧ x ≤ 2 + 114) := by
    intro x hx
    obtain ⟨h1, hx⟩ := mem_erase.mp hx
    obtain ⟨h0, hx⟩ := mem_erase.mp hx
    have h := mem_Icc.mp (sub hx)
    exact mem_filter.mpr ⟨hx, by omega, by omega⟩
  have right : (A.erase 115).erase 116 ⊆ A.filter (fun x => (0:ℤ) ≤ x ∧ x ≤ 0 + 114) := by
    intro x hx
    obtain ⟨h116, hx⟩ := mem_erase.mp hx
    obtain ⟨h115, hx⟩ := mem_erase.mp hx
    have h := mem_Icc.mp (sub hx)
    exact mem_filter.mpr ⟨hx, by omega, by omega⟩
  obtain ⟨h0,h1⟩ := both_erased_sites h69 ((card_le_card left).trans (cap 2))
  obtain ⟨h115,h116⟩ := both_erased_sites h69 ((card_le_card right).trans (cap 0))
  exact ⟨h0,h1,h115,h116⟩

end FivePointed
