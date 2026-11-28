import GridFiveRows

/-! The entire contribution of a single terminal whose successor is divisible by five. -/
namespace CoreTwoFive
open SevenForce

theorem mixed_wallet_le (x : ℕ × ℕ) (hj : 0 < x.2) : goodWallet x ≤ 1099/1000 := by
  let p := gridFiveValue x - 1
  have hval : p+1 = gridFiveValue x := by
    have pos : 0 < gridFiveValue x := by unfold gridFiveValue; positivity
    exact Nat.sub_add_cancel (by omega)
  have div : 5 ∣ p+1 := by
    rw [hval]
    exact dvd_mul_of_dvd_right (dvd_pow_self 5 hj.ne') _
  change (if 5 < p ∧ p % 3 = 1 ∧ p.Prime then gain p * price p else 1) ≤ (1099/1000:ℚ)
  split_ifs with h
  · by_cases small : p < 23
    · have eq : p = 19 := by omega
      rw [eq]
      decide +kernel
    · have big : (23:ℚ) ≤ p := by exact_mod_cast (show 23 ≤ p by omega)
      calc
        gain p * price p ≤ gain p * ((p:ℚ)/(p-1)) := by
          apply mul_le_mul_of_nonneg_left (price_le _)
          unfold gain
          positivity
        _ = ((p:ℚ)+1)/(p-1) := by
          unfold gain
          exact div_mul_div_cancel₀ (by linarith : (p:ℚ) ≠ 0)
        _ ≤ _ := (div_le_iff₀ (by linarith)).mpr (by linarith)
  · norm_num

/-- When the small exceptional primes 11 and 17 are absent, a terminal
congruent to two modulo three has a substantially smaller gain. -/
theorem bad_wallet_le_except {p : ℕ} (big : 5 < p) (prime : p.Prime) (residue : p%3=2)
    (n11 : p ≠ 11) (n17 : p ≠ 17) : gain p * price p ≤ 1055/1000 := by
  by_cases small : p < 39
  · have cases : ∀ x : Fin 39, 5 < x.val → x.val.Prime → x.val%3=2 →
        x.val ≠ 11 → x.val ≠ 17 → x.val = 23 ∨ x.val = 29 := by decide +kernel
    have h : p = 23 ∨ p = 29 := cases ⟨p,small⟩ big prime residue n11 n17
    rcases h with rfl | rfl <;> decide +kernel
  · have bound : (39:ℚ) ≤ p := by exact_mod_cast (show 39 ≤ p by omega)
    calc
      gain p * price p ≤ gain p * ((p:ℚ)/(p-1)) := by
        apply mul_le_mul_of_nonneg_left (price_le _)
        unfold gain
        positivity
      _ = ((p:ℚ)+1)/(p-1) := by
        unfold gain
        exact div_mul_div_cancel₀ (by linarith : (p:ℚ) ≠ 0)
      _ ≤ _ := (div_le_iff₀ (by linarith)).mpr (by linarith)

theorem bad_wallet_le {p : ℕ} (big : 5 < p) (prime : p.Prime) (residue : p%3=2) :
    gain p * price p ≤ 1122/1000 := by
  by_cases n11 : p = 11
  · subst p
    decide +kernel
  by_cases n17 : p = 17
  · subst p
    decide +kernel
  exact (bad_wallet_le_except big prime residue n11 n17).trans (by norm_num)

end CoreTwoFive
