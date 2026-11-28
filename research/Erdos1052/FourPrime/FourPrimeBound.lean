import RawPrices
import Global

/-! The four finite capacity constraints combine with the exact two-adic cost identity. -/
namespace UnitaryCost

theorem donor_product (s : Scenario) (T : Finset ℕ) :
    (∏ p ∈ T, donorBonus s p) ≤ ∏ p ∈ Finset.range 20000, donorBonus s p := by
  calc ∏ p ∈ T, donorBonus s p = ∏ p ∈ T ∩ Finset.range 20000, donorBonus s p := by
         symm
         apply Finset.prod_subset Finset.inter_subset_left
         intro p hp hpp
         have bad : ¬p<20000 := fun hl => hpp (Finset.mem_inter.mpr ⟨hp, Finset.mem_range.mpr hl⟩)
         simp [donorBonus, bad]
       _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
         (fun p _ => (show 0 ≤ (1:ℚ) by decide).trans (donorBonus_ge_one _ p))
         (fun p _ _ => donorBonus_ge_one _ p)

theorem priced_weight {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n) :
    2 ≤ ((1+1/(2:ℚ)^n.factorization 2)*base2^(n.factorization 2+1)) *
      (∏ p ∈ Finset.range 20000, donorBonus (actual n) p) *charge^(limit (actual n)) := by
  let s := actual n
  let T := n.primeFactors.erase 2
  have hPr : (∏ p ∈ T, (1+1/(p:ℚ)^n.factorization p)) ≤
      (∏ p ∈ Finset.range 20000, donorBonus s p)*(base2^(n.factorization 2+1)*charge^(limit s)) := by
    calc ∏ p ∈ T, (1+1/(p:ℚ)^n.factorization p) ≤
           ∏ p ∈ T, donorBonus s p * (base2^((1+p^n.factorization p).factorization 2) *
             charge^(tickets s p (n.factorization p))) := by
               apply Finset.prod_le_prod (fun p _ => by positivity)
               exact fun p hp => donor_local h h3 hp
         _ = (∏ p ∈ T, donorBonus s p)*(base2^(n.factorization 2+1)*charge^(∑ p ∈ T,tickets s p (n.factorization p))) := by
               rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
                 Finset.prod_pow_eq_pow_sum,cost_identity h]
         _ ≤ _ := by
           have hb : 0≤base2^(n.factorization 2+1) := by norm_num [base2]
           have hc : 0≤charge^(∑ p ∈ T,tickets s p (n.factorization p)) := by norm_num [charge]
           exact mul_le_mul (donor_product _ _) (mul_le_mul_of_nonneg_left
             (pow_le_pow_right₀ charge_one (all_tickets h)) hb) (mul_nonneg hb hc)
             (Finset.prod_nonneg fun p _ => (by norm_num : (0:ℚ)≤1).trans (donorBonus_ge_one _ p))
  conv_lhs => rw [← weight_eq h]
  exact (mul_le_mul_of_nonneg_left hPr (by positivity)).trans_eq (by dsimp [s]; ring)

theorem seed_under_1440 {a : ℕ} (lo : 4≤a) (hi : a<1440) :
    (1+1/(2:ℚ)^a)*base2^(a+1) ≤ 43/40 := by
  have at_bounds (u v : ℕ) (hu : u≤a) (hv : a≤v) :
      (1+1/(2:ℚ)^a)*base2^(a+1) ≤ (1+1/(2:ℚ)^u)*base2^(v+1) := by
    have hk : (2:ℚ)^u ≤ 2^a := pow_le_pow_right₀ (by norm_num) hu
    exact mul_le_mul (add_le_add_right (one_div_le_one_div_of_le (by positivity) hk) 1)
      (pow_le_pow_right₀ base2_one (by omega)) (by norm_num [base2]) (by positivity)
  by_cases hu : a<20
  · exact (at_bounds 4 19 lo (by omega)).trans (by norm_num [base2])
  · exact (at_bounds 20 1439 (by omega) (by omega)).trans (by decide +kernel)

theorem lower_1440_of_certificate
    (cert : ∀ s : Scenario, (43/40:ℚ)*(∏ p ∈ Finset.range 20000, donorBonus s p)*charge^(limit s) < 2)
    {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n) : 1440 ≤ n.factorization 2 := by
  by_contra! bad
  have seed := seed_under_1440 (four_le h h3) bad
  have bound := priced_weight h h3
  have hprod : 0 ≤ ∏ p ∈ Finset.range 20000, donorBonus (actual n) p :=
    Finset.prod_nonneg fun p _ => (by norm_num : (0:ℚ)≤1).trans (donorBonus_ge_one _ p)
  have up := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right seed hprod)
    (by norm_num [charge] : 0≤charge^(limit (actual n)))
  exact (not_lt_of_ge (bound.trans up)) (cert (actual n))

end UnitaryCost
