import CostBudget

/-! Odd-prime valuations in the multiplicative identity for unitary perfect numbers. -/

namespace UnitaryCost

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

/-- For an odd prime, the valuations of all component successors add up to its full exponent. -/
theorem odd_valuation_identity {n ℓ : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : ℓ.Prime) (ho : ℓ ≠ 2) :
    ∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization ℓ = n.factorization ℓ := by
  have fact := congrArg (fun m : ℕ => m.factorization ℓ) (prod_eq_two_mul h)
  change (∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)).factorization ℓ =
    (2 * n).factorization ℓ at fact
  rw [Nat.factorization_prod (fun q _ => by omega), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by norm_num) h.2.ne', Finsupp.add_apply] at fact
  have hnd : ¬ℓ ∣ 2 := fun hd => ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  simpa [Nat.factorization_eq_zero_of_not_dvd hnd] using fact

/-- Each first-power odd component with successor divisible by ℓ spends one unit of its valuation. -/
theorem simple_donor_budget {n ℓ : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : ℓ.Prime) (ho : ℓ ≠ 2) :
    ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1 ∧ ℓ ∣ q+1)).card ≤
      n.factorization ℓ := by
  let s := (n.primeFactors.erase 2).filter (fun q => n.factorization q = 1 ∧ ℓ ∣ q+1)
  have hsub : s ⊆ n.primeFactors := fun q hq =>
    Finset.mem_of_mem_erase ((Finset.mem_filter.mp hq).1)
  calc
    s.card = ∑ _q ∈ s, (1 : ℕ) := by simp
    _ ≤ ∑ q ∈ s, (1 + q ^ n.factorization q).factorization ℓ := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨_, he, hd⟩ := Finset.mem_filter.mp hq
      rw [he, pow_one]
      exact (hp.dvd_iff_one_le_factorization (by omega)).mp (by simpa [Nat.add_comm] using hd)
    _ ≤ ∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization ℓ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ = n.factorization ℓ := odd_valuation_identity h hp ho

end UnitaryCost
