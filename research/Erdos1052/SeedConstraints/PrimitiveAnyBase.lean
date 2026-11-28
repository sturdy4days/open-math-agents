import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! A primitive prime divisor of a power-plus-one at any odd prime index avoiding the base plus one. -/

namespace BinarySeed
open Finset

theorem prime_factor_order {b l : ℕ} (hb : 2≤b) (hl : l.Prime) (hl2 : 2<l)
    (avoids : ¬l∣b+1) : ∃ r : ℕ, r.Prime ∧ 2*l ∣ r-1 ∧ r∣b^l+1 := by
  have hodd : Odd l := hl.odd_iff.mpr (by omega)
  have hd := Odd.nat_add_dvd_pow_add_pow b 1 hodd
  rw [one_pow] at hd
  obtain ⟨k,hk⟩ := hd
  have big : b^2 ≤ b^l := Nat.pow_le_pow_right (by omega) (by omega)
  have hk1 : k ≠ 1 := by rintro rfl; rw [mul_one] at hk; nlinarith
  obtain ⟨r,hr,hrk⟩ := Nat.exists_prime_and_dvd hk1
  have rdiv : r∣b^l+1 := hk ▸ dvd_mul_of_dvd_right hrk _
  have : Fact r.Prime := ⟨hr⟩
  have isum : (k:ℤ) = ∑ i ∈ range l, (-(b:ℤ))^i := by
    apply mul_right_cancel₀ (show (1-(-(b:ℤ)))≠0 by omega)
    rw [geom_sum_mul_neg, hodd.neg_pow]
    have hi : (b:ℤ)^l+1 = ((b:ℤ)+1)*(k:ℤ) := by exact_mod_cast hk
    linarith only [hi]
  have ncommon : ¬r∣b+1 := by
    intro rd
    have bz := (ZMod.natCast_eq_zero_iff _ _).mpr rd
    push_cast at bz
    have bm : -(b:ZMod r)=1 := by linear_combination -bz
    have s := congrArg (fun z : ℤ => (z : ZMod r)) isum
    push_cast at s
    simp [bm] at s
    have kz := (ZMod.natCast_eq_zero_iff _ _).mpr hrk
    have rl : r∣l := (ZMod.natCast_eq_zero_iff _ _).mp (s.symm.trans kz)
    exact avoids ((Nat.prime_dvd_prime_iff_eq hr hl).mp rl ▸ rd)
  have z : (b:ZMod r)^l+1=0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr rdiv
  have zp : (b:ZMod r)^l = -1 := by linear_combination z
  have nz : (b:ZMod r) ≠ 0 := by
    intro h
    rw [h,zero_pow (by omega : l ≠ 0)] at zp
    exact (zero_ne_one : (0:ZMod r) ≠ 1) (by simpa using congrArg Neg.neg zp)
  let d := orderOf (b:ZMod r)
  have dd : d ∣ l*2 := orderOf_dvd_of_pow_eq_one (by rw [pow_mul,zp]; norm_num)
  have dr : d ∣ r-1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  have ld : l∣d := by
    by_contra notd
    have co := (hl.coprime_iff_not_dvd.mpr notd).symm
    have ds : d∣2 := co.dvd_of_dvd_mul_left dd
    have pp : (b:ZMod r)^2=1 := orderOf_dvd_iff_pow_eq_one.mp ds
    obtain ⟨s,h⟩ := hodd
    rw [h,pow_succ,pow_mul,pp,one_pow,one_mul] at zp
    have zr : ((b+1:ℕ):ZMod r)=0 := by push_cast; linear_combination zp
    exact ncommon ((ZMod.natCast_eq_zero_iff _ _).mp zr)
  have dv := ld.trans dr
  have rb := hr.two_le
  have lb := Nat.le_of_dvd (by omega : 0<r-1) dv
  have evenr : 2∣r-1 := by have := Nat.odd_iff.mp (hr.odd_iff.mpr (by omega)); omega
  exact ⟨r,hr,hodd.coprime_two_left.mul_dvd_of_dvd_of_dvd evenr dv,rdiv⟩

#print axioms prime_factor_order
end BinarySeed
