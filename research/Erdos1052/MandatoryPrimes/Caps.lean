import RawCaps
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

namespace SevenForce

private def cap (q : ℕ) : ℕ := max 401 (rawCap q)

def price (q : ℕ) : ℚ := min ((q:ℚ)/(q-1)) (1 + (cap q : ℚ)/1000000)

theorem price_le (q : ℕ) : price q ≤ (q:ℚ)/(q-1) := min_le_left ..

theorem price_one (q : ℕ) (hq : 3<q) : 1≤price q := by
  have ht : (3:ℚ)<q := by exact_mod_cast hq
  apply le_min
  · apply (le_div_iff₀ (by linarith)).mpr
    linarith
  · have : (0:ℚ) ≤ (cap q:ℚ)/1000000 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
    linarith

/-- Beyond this cutoff every possible parent fits below the price cap of every child. -/
theorem large_edge {p q : ℕ} (hp : 5000<p) (hq : 3<q) (hb : 2*q≤p+1) :
    ((p+1:ℚ)/p)*price p ≤ price q := by
  have hpp : (5000:ℚ)<p := by exact_mod_cast hp
  have hqq : (3:ℚ)<q := by exact_mod_cast hq
  have hk : (2:ℚ)*q≤p+1 := by exact_mod_cast hb
  calc
    _ ≤ ((p+1:ℚ)/p)*((p:ℚ)/(p-1)) := mul_le_mul_of_nonneg_left (price_le p) (by positivity)
    _ = ((p+1:ℚ)/(p-1)) := div_mul_div_cancel₀ (by linarith : (p:ℚ)≠0)
    _ ≤ price q := by
      apply le_min
      · apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
        nlinarith
      · have hc : (401:ℚ)≤cap q := by exact_mod_cast (le_max_left 401 _ : 401≤cap q)
        apply (div_le_iff₀ (by linarith)).mpr
        nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr (show 1≤(p:ℚ) by linarith))]

end SevenForce
