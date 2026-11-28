import OddExponent

/-! Two different prime-power factors of the unitary-divisor product cannot
supply the same odd prime greater than 3 when 3 is the sole repeated odd prime. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

namespace OddExponent

theorem incompatible_suppliers {n p r z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ x : ℕ, x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n ↔ x = 3)
    (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors) (hne : p ≠ r)
    (hz : z.Prime) (hz3 : 3 < z)
    (hpz : z ∣ 1 + p ^ n.factorization p) (hrz : z ∣ 1 + r ^ n.factorization r) : False := by
  let f := fun x : ℕ => 1 + x ^ n.factorization x
  have hsub : ({p, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> assumption
  have hd := Finset.prod_dvd_prod_of_subset _ _ f hsub
  change (∏ x ∈ ({p,r} : Finset ℕ), f x) ∣ ∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x) at hd
  rw [prod_eq_two_mul hn] at hd
  have hboth : f p * f r ∣ 2*n := by simpa [hne] using hd
  have hsq : z^2 ∣ 2*n := by rw [pow_two]; exact (Nat.mul_dvd_mul hpz hrz).trans hboth
  have hc : (z^2).Coprime 2 := ((hz.odd_iff.mpr (by omega)).pow).coprime_two_right
  have := (hs z).mp ⟨hz, by omega, hc.dvd_of_dvd_mul_left hsq⟩
  omega

#print axioms incompatible_suppliers
end OddExponent
