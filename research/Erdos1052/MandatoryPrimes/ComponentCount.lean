import CostBudget

/-! A rank bound from the two-adic component budget. -/
namespace SevenForce
open Finset

/-- Each odd prime-power component has even successor and spends at least one
unit of the available two-adic valuation. This holds for every unitary perfect n. -/
theorem primeFactors_card_le {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n) :
    n.primeFactors.card ≤ n.factorization 2 + 2 := by
  have h : (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
    rw [←UnitaryCost.cost_identity unit]
    calc
      _ = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro p hp
        obtain ⟨ne,mem⟩ := mem_erase.mp hp
        have prime := Nat.prime_of_mem_primeFactors mem
        have odd : Odd (p^n.factorization p) := (prime.odd_of_ne_two ne).pow
        have dvd : 2 ∣ 1+p^n.factorization p := by
          simpa [Nat.add_comm] using (even_iff_two_dvd.mp odd.add_one)
        exact Nat.prime_two.factorization_pos_of_dvd (by omega : 1+p^n.factorization p ≠ 0) dvd
  rw [card_erase_of_mem (UnitaryCost.two_mem unit)] at h
  omega

end SevenForce
