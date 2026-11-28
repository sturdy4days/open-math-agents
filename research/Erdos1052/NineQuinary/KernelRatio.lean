import KernelLedger
import GridBasics
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace CoreTwoFive
open Finset SevenForce

def factor (p k : ℕ) : ℚ := (1+(p:ℚ)^k)/(p:ℚ)^k

theorem factor_mono {p a k : ℕ} (hp : 1<p) (hk : k≤a) : factor p a ≤ factor p k := by
  have pos : 0<(p:ℚ) := by exact_mod_cast (show 0<p by omega)
  have one : 1≤(p:ℚ) := by exact_mod_cast hp.le
  have lb := pow_le_pow_right₀ one hk
  unfold factor
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

theorem ratio_balance {a f : ℕ} {S : Finset ℕ} (h : Kernel a f S) :
    factor 2 a * (10/9:ℚ) * factor 5 f * (∏p∈S,gain p) = 2 := by
  have rat : ((2:ℚ)^a+1)*10*(5^f+1)*(∏p∈S,((p:ℚ)+1)) =
      2^(a+1)*9*5^f*(∏p∈S,(p:ℚ)) := by
    have e := congrArg (Nat.cast : ℕ→ℚ) h.balance
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_prod,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using e
  have nz : (∏p∈S,(p:ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p mp =>
    by exact_mod_cast (h.ordinary p mp).1.ne_zero)
  simp only [gain, prod_div_distrib,factor]
  rw [pow_succ] at rat
  field_simp
  norm_num1 at *
  linear_combination rat

end CoreTwoFive
