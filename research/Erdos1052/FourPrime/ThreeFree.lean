import CostBudget

/-! Exponent restrictions for a unitary perfect number coprime to three. -/

namespace UnitaryCost

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

/-- Any component whose base is minus one modulo three occurs to even exponent. -/
theorem exponent_even_of_mod_three {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h3 : ¬ 3 ∣ n) (hq : q % 3 = 2) : n.factorization q % 2 = 0 := by
  by_contra hodd
  have he : n.factorization q = 2 * (n.factorization q / 2) + 1 := by omega
  have hmem : q ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hstep : 1 + q ^ n.factorization q ∣ 2 * n := by
    rw [← prod_eq_two_mul h]
    exact Finset.dvd_prod_of_mem _ hmem
  have hs : (q ^ 2) % 3 = 1 := by
    rw [Nat.pow_mod q 2 3, hq]
  have hres : q ^ n.factorization q % 3 = 2 := by
    conv_lhs => rw [he, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod (q ^ 2), hs, one_pow, hq]
    decide
  have hd : 3 ∣ 1 + q ^ n.factorization q := by omega
  exact h3 ((Nat.prime_three.dvd_mul.mp (hd.trans hstep)).resolve_left (by decide))

theorem two_exponent_even {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) :
    n.factorization 2 % 2 = 0 :=
  exponent_even_of_mod_three h h3 (by decide)

theorem five_exponent_even {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) :
    n.factorization 5 % 2 = 0 :=
  exponent_even_of_mod_three h h3 (by decide)

theorem five_exponent_cases {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) :
    n.factorization 5 ≤ 2 ∨ 4 ≤ n.factorization 5 := by
  have := five_exponent_even h h3
  omega

end UnitaryCost
