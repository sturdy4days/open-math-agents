import RankPrices

/-! A price per odd prime component yields a bound on the number of distinct odd prime factors. -/

namespace UnitaryCost

open FixedProduct

theorem rank_local {p n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n)
    (hmem : p ∈ n.primeFactors.erase 2) :
    1+1/(p:ℚ)^n.factorization p ≤ rankBonus (actual n) p *
        (base2 * charge^(tickets (actual n) p (n.factorization p))) := by
  have hp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hmem)
  have hp5 := large_odd_prime h3 hmem
  have he := factor_pos (Finset.mem_of_mem_erase hmem)
  have hp1 : 1 ≤ p := by omega
  have hpRat : (1:ℚ) ≤ p := by exact_mod_cast hp1
  have bp : (0:ℚ)<base2 := by norm_num [base2]
  have bpc : (0:ℚ)<charge := by norm_num [charge]
  let s := actual n
  let e := n.factorization p
  change 1+1/(p:ℚ)^e ≤ rankBonus s p * (base2*charge^(tickets s p e))
  by_cases hL : p < 20000
  · have hc : candidate p=true := by simp [candidate,hp5,hL,prime_screened_wide hp]
    by_cases h1 : e=1
    · have hA : allowedSimple s p := by
        refine ⟨simple_residue h h3 (Finset.mem_of_mem_erase hmem) h1, fun hx => (mem_low p n).mpr ⟨hx,?_⟩⟩
        change e ≤ cap p
        simp [h1,cap]; split <;> omega
      have hb : value (rankRightPrice s p) ≤ rankBonus s p := by
        simp only [rankBonus, factor, hc, if_true]
        exact le_max_of_le_right (le_max_right _ _)
      rw [rankRightPrice, if_pos hA, raw_value hp1, pow_one, pow_one] at hb
      simpa only [h1, pow_one, tickets, if_true] using (div_le_iff₀ (by positivity)).mp hb
    · have rep : allowance s p ≤ e := by
        unfold allowance
        split
        · rename_i hh
          have hnot := hh.2
          obtain rfl := hh.1
          have hbig : ¬ n.factorization 5 ≤ 2 := fun ht =>
            hnot ((mem_low 5 n).mpr ⟨by decide, by simpa [cap] using ht⟩)
          exact (five_exponent_cases h h3).resolve_left hbig
        · exact (show 2 ≤ e by unfold e at *; omega)
      have hb : value (leftPrice s p) ≤ rankBonus s p := by
        simp only [rankBonus, factor, hc, if_true]
        exact le_max_of_le_right (le_max_left _ _)
      rw [leftPrice, raw_value hp1, pow_one, pow_zero, mul_one] at hb
      calc 1+1/(p:ℚ)^e ≤ 1+1/(p:ℚ)^(allowance s p) := by gcongr
           _ ≤ _ := by simpa [tickets, h1] using (div_le_iff₀ bp).mp hb
  · have hpL : (20000:ℚ) ≤ p := by exact_mod_cast (show 20000 ≤ p by omega)
    have hpow : (p:ℚ) ≤ (p:ℚ)^e := by simpa using pow_le_pow_right₀ hpRat he
    calc 1+1/(p:ℚ)^e ≤ 1+1/(20000:ℚ) := by gcongr; exact hpL.trans hpow
         _ = base2 := by norm_num [base2]
         _ ≤ base2*charge^(tickets s p e) := le_mul_of_one_le_right bp.le (one_le_pow₀ charge_one)
         _ ≤ _ := le_mul_of_one_le_left (by positivity) (rankBonus_ge_one s p)

theorem rank_product (s : Scenario) (T : Finset ℕ) :
    (∏ p ∈ T, rankBonus s p) ≤ ∏ p ∈ Finset.range 20000, rankBonus s p := by
  calc ∏ p ∈ T, rankBonus s p = ∏ p ∈ T ∩ Finset.range 20000, rankBonus s p := by
         symm
         apply Finset.prod_subset Finset.inter_subset_left
         intro p hp hpp
         have bad : ¬p<20000 := fun hl => hpp (Finset.mem_inter.mpr ⟨hp, Finset.mem_range.mpr hl⟩)
         simp [rankBonus, factor, candidate, bad]
       _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
         (fun p _ => (show 0 ≤ (1:ℚ) by decide).trans (rankBonus_ge_one _ p))
         (fun p _ _ => rankBonus_ge_one _ p)

theorem rank_priced_weight {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n) :
    2 ≤ (1+1/(2:ℚ)^n.factorization 2) * (∏ p ∈ Finset.range 20000, rankBonus (actual n) p) *
      base2^(n.primeFactors.erase 2).card * charge^(limit (actual n)) := by
  let s := actual n
  let T := n.primeFactors.erase 2
  have hb : 0 ≤ base2 := by norm_num [base2]
  have hc : 0 ≤ charge := by norm_num [charge]
  have hPr : (∏ p ∈ T, (1+1/(p:ℚ)^n.factorization p)) ≤
      (∏ p ∈ Finset.range 20000, rankBonus s p)*(base2^T.card * charge^(limit s)) := by
    calc ∏ p ∈ T, (1+1/(p:ℚ)^n.factorization p) ≤
           ∏ p ∈ T, rankBonus s p * (base2 * charge^(tickets s p (n.factorization p))) := by
               apply Finset.prod_le_prod (fun p _ => by positivity)
               exact fun p hp => rank_local h h3 hp
         _ = (∏ p ∈ T, rankBonus s p)*(base2^T.card*charge^(∑ p ∈ T,tickets s p (n.factorization p))) := by
               rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_pow_eq_pow_sum]
         _ ≤ _ := mul_le_mul (rank_product _ _) (mul_le_mul_of_nonneg_left
             (pow_le_pow_right₀ charge_one (all_tickets h)) (by positivity)) (by positivity)
             (Finset.prod_nonneg fun p _ => (by norm_num : (0:ℚ)≤1).trans (rankBonus_ge_one _ p))
  conv_lhs => rw [← weight_eq h]
  exact (mul_le_mul_of_nonneg_left hPr (by positivity)).trans_eq (by dsimp [s,T]; ring)

theorem rank_lower_of_certificate
    (cert : ∀ s : Scenario, (1000001/1000000:ℚ) *
      (∏ p ∈ Finset.range 20000, rankBonus s p) * base2^1039 * charge^(limit s) < 2)
    {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n) (ha : 242 ≤ n.factorization 2) :
    1040 ≤ (n.primeFactors.erase 2).card := by
  by_contra! bad
  have seed : 1+1/(2:ℚ)^n.factorization 2 ≤ 1000001/1000000 := by
    calc 1+1/(2:ℚ)^n.factorization 2 ≤ 1+1/(2:ℚ)^242 := by gcongr; norm_num
         _ ≤ _ := by norm_num
  have prod_nonneg : 0 ≤ ∏ p ∈ Finset.range 20000, rankBonus (actual n) p :=
    Finset.prod_nonneg fun p _ => (by norm_num : (0:ℚ)≤1).trans (rankBonus_ge_one _ p)
  have pow_le := pow_le_pow_right₀ base2_one (show (n.primeFactors.erase 2).card ≤ 1039 by omega)
  have hb : 0 ≤ base2 := by norm_num [base2]
  have hc : 0 ≤ charge := by norm_num [charge]
  have up := mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_right seed prod_nonneg) pow_le
      (pow_nonneg hb _) (mul_nonneg (by norm_num : (0:ℚ) ≤ 1000001/1000000) prod_nonneg))
    (pow_nonneg hc (limit (actual n)))
  exact (not_lt_of_ge ((rank_priced_weight h h3).trans up)) (cert (actual n))

end UnitaryCost
