import FourPrimeBound

/-! Recover the strongest even exponent excluded by the existing sixteen product tables. -/
namespace UnitaryCost

def sharpSeed : ℚ := 107680585/100000000

theorem sharpen_scenario (s : Scenario) (w : ℕ → ℕ)
    (rows : ∀ j < 200, block s j (w j) ≤ w (j+1)) (start : w 0 = 1000000000000)
    (end_bound : sharpSeed*((w 200:ℚ)/1000000000000)*charge^(limit s)<2) :
    sharpSeed*(∏ p ∈ Finset.range 20000, donorBonus s p)*charge^(limit s)<2 := by
  have h := join_blocks s w 200 rows
  rw [start] at h
  change (1000000000000:ℚ)*(∏ p ∈ Finset.range 20000, donorBonus s p) ≤ w 200 at h
  have rat : (∏ p ∈ Finset.range 20000, donorBonus s p) ≤ (w 200:ℚ)/1000000000000 := by linarith
  exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rat (by norm_num [sharpSeed]))
    (by norm_num [charge] : 0≤charge^(limit s)))).trans_lt end_bound

theorem lower_1480_of_certificate
    (cert : ∀ s : Scenario, sharpSeed*(∏ p ∈ Finset.range 20000, donorBonus s p)*charge^(limit s)<2)
    {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n) (ha : 20 ≤ n.factorization 2) :
    1480 ≤ n.factorization 2 := by
  by_contra! bad
  set a := n.factorization 2
  have hTwo : (2:ℚ)^20 ≤ 2^a := pow_le_pow_right₀ (by norm_num) ha
  have hOne := add_le_add_right (one_div_le_one_div_of_le (by positivity) hTwo) (1:ℚ)
  have hB : base2^(a+1)≤base2^1480 := pow_le_pow_right₀ base2_one (by omega)
  have seed : (1+1/(2:ℚ)^a)*base2^(a+1) ≤ sharpSeed :=
    (mul_le_mul hOne hB (by norm_num [base2]) (by positivity)).trans (by decide +kernel)
  have P : 0 ≤ ∏ p ∈ Finset.range 20000, donorBonus (actual n) p :=
    Finset.prod_nonneg fun p _ => (by norm_num : (0:ℚ)≤1).trans (donorBonus_ge_one _ p)
  have bound := priced_weight h h3
  have up := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right seed P)
    (by norm_num [charge] : 0≤charge^(limit (actual n)))
  exact (not_lt_of_ge (bound.trans up)) (cert (actual n))

end UnitaryCost
