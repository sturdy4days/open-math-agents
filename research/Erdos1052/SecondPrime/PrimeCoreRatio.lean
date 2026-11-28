import PrimeCoreLedger
import KernelRatio

namespace PrimeCore
open Finset CoreTwoFive SevenForce

theorem ratio_balance {a q f : ℕ} {S : Finset ℕ} (h : Kernel a q f S) :
    factor 2 a * factor q f * (∏p∈S,gain p) = 3/2 := by
  have rat : (2:ℚ)*(2^a+1)*((q:ℚ)^f+1)*(∏p∈S,((p:ℚ)+1)) =
      3*2^a*(q:ℚ)^f*(∏p∈S,(p:ℚ)) := by
    have e := congrArg (Nat.cast : ℕ→ℚ) h.balance
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_prod,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using e
  have qpos : (0:ℚ)<q := by exact_mod_cast h.prime.pos
  have nz : (∏p∈S,(p:ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p mp =>
    by exact_mod_cast (h.ordinary p mp).1.ne_zero)
  simp only [gain,prod_div_distrib,factor]
  field_simp
  norm_num1 at *
  linear_combination rat

theorem factor_base_bound {q k f : ℕ} (kbig : 1<k) (hk : k≤q) (hf : 2≤f) :
    factor q f ≤ factor k 2 := by
  have qbig : 1<q := lt_of_lt_of_le kbig hk
  apply (factor_mono qbig hf).trans
  have qp : (0:ℚ)<q := by exact_mod_cast (show 0<q by omega)
  have kp : (0:ℚ)<k := by exact_mod_cast (show 0<k by omega)
  have kq : (k:ℚ)≤q := by exact_mod_cast hk
  have squares := pow_le_pow_left₀ kp.le kq 2
  unfold factor
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

theorem apply_ratio {a q f A Q : ℕ} {S : Finset ℕ} (h : Kernel a q f S)
    (ha : A≤a) (hq : Q≤q) (big : 1<Q) (hf : 2≤f) {g : ℚ}
    (bound : (∏p∈S,gain p)<g) (check : factor 2 A*factor Q 2*g ≤ 3/2) : False := by
  have cap : factor 2 a * factor q f ≤ factor 2 A * factor Q 2 := by
    apply mul_le_mul (factor_mono (by decide) ha) (factor_base_bound big hq hf)
    · unfold factor; positivity
    · unfold factor; positivity
  have nonneg : 0≤∏p∈S,gain p := prod_nonneg (fun p _ => by unfold gain; positivity)
  have kp : (0:ℚ)<Q := by exact_mod_cast (show 0<Q by omega)
  have den : 0<factor 2 A*factor Q 2 := by unfold factor; positivity
  have lim := (mul_le_mul_of_nonneg_right cap nonneg).trans_lt (mul_lt_mul_of_pos_left bound den)
  rw [ratio_balance h] at lim
  exact (not_lt_of_ge check) lim

end PrimeCore
