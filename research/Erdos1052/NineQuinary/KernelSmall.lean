import KernelRatio
import SmallGains

/-! No kernel with odd core (3^2 5^f), (f≥2), and binary exponent at most eight. -/
namespace CoreTwoFive
open Finset SevenForce

theorem small_kernel_impossible {a f : ℕ} {S : Finset ℕ} (h : Kernel a f S)
    (hf : 2 ≤ f) (ha : a ≤ 8) : False := by
  have cmp5 : factor 5 f ≤ 26/25 := by
    exact (factor_mono (by decide : 1<5) hf).trans (by norm_num [factor])
  have pn : 0 ≤ ∏ p∈S,gain p := prod_nonneg (fun p _ => by unfold gain; positivity)
  have f5 : 0 ≤ factor 5 f := by unfold factor; positivity
  have f2 : 0 ≤ factor 2 a := by unfold factor; positivity
  have contra {x y : ℚ} (bound2 : factor 2 a ≤ x) (boundS : (∏ p∈S,gain p) ≤ y)
      (tooSmall : x*(10/9)*(26/25)*y < 2) : False := by
    have xp := f2.trans bound2
    have cap : factor 2 a*(10/9)*factor 5 f*(∏ p∈S,gain p) ≤ x*(10/9)*(26/25)*y := by
      exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_right bound2 (by norm_num)) cmp5 f5 (by positivity))
        boundS pn (by positivity)
    rw [ratio_balance h] at cap
    exact (not_lt_of_ge cap) tooSmall
  have rank := ordinary_card h
  by_cases big : 5 ≤ a
  · apply contra ((factor_mono (by decide : 1<2) big).trans (show factor 2 5 ≤ 33/32 by norm_num [factor]))
      (ordinary_seven h (by omega))
    norm_num
  · have small : a ≤ 4 := by omega
    have y := ordinary_coarse h
    interval_cases a <;> first | omega | exact contra le_rfl y (by norm_num [factor])

end CoreTwoFive
