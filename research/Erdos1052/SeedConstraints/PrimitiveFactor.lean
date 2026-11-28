import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! A large prime divisor for odd-indexed powers when the base plus one is prime. -/

namespace BinarySeed

theorem large_prime_of_prime_succ {b l : ℕ} (hb : 2≤b) (hq : (b+1).Prime)
    (hl : l.Prime) (large : b+1<l) : ∃ r : ℕ, r.Prime ∧ l<r ∧ r∣b^l+1 := by
  have hodd : Odd l := hl.odd_iff.mpr (by omega)
  have qodd : Odd (b+1) := hq.odd_iff.mpr (by omega)
  have bd2 : 2∣b := by have := Nat.odd_iff.mp qodd; omega
  have hdiv := Odd.nat_add_dvd_pow_add_pow b 1 hodd
  rw [one_pow] at hdiv
  obtain ⟨k,hk⟩ := hdiv
  have big : b^2 ≤ b^l := Nat.pow_le_pow_right (by omega) (by omega)
  have hk1 : k ≠ 1 := by rintro rfl; rw [mul_one] at hk; nlinarith
  obtain ⟨r,hr,hrk⟩ := Nat.exists_prime_and_dvd hk1
  have hrn : r∣b^l+1 := hk ▸ dvd_mul_of_dvd_right hrk _
  have : Fact (b+1).Prime := ⟨hq⟩
  have vl := padicValNat.pow_add_pow (p:=b+1) (x:=b) (y:=1) qodd
    (dvd_refl _) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) hodd
  have nl : ¬b+1∣l := fun d => by have := (Nat.prime_dvd_prime_iff_eq hq hl).mp d; omega
  rw [one_pow,padicValNat_self,padicValNat.eq_zero_of_not_dvd nl,add_zero] at vl
  have rnq : r ≠ b+1 := by
    intro eq
    subst r
    have dd : (b+1)^2 ∣ b^l+1 := by rw [hk,pow_two]; exact Nat.mul_dvd_mul_left _ hrk
    have value := (padicValNat_dvd_iff_le (p:=b+1) (by positivity)).mp dd
    omega
  have rn2 : r ≠ 2 := by
    rintro rfl
    have d := dvd_pow bd2 (by omega : l≠0)
    have := Nat.dvd_sub hrn d
    simp at this
  have : Fact r.Prime := ⟨hr⟩
  have z : (b:ZMod r)^l+1=0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hrn
  have zp : (b:ZMod r)^l = -1 := by linear_combination z
  have nz : (b:ZMod r) ≠ 0 := by
    intro h
    rw [h,zero_pow (by omega : l ≠ 0)] at zp
    exact (zero_ne_one : (0:ZMod r) ≠ 1) (by simpa using congrArg Neg.neg zp)
  let d := orderOf (b:ZMod r)
  have dd : d ∣ l*2 := orderOf_dvd_of_pow_eq_one (by rw [pow_mul,zp]; norm_num)
  have dr : d ∣ r-1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  have bigr : l<r := by
    by_contra! small
    have rpos := hr.two_le
    have dpos := Nat.pos_of_dvd_of_pos dr (by omega)
    have dle := Nat.le_of_dvd (by omega : 0<r-1) dr
    have co : d.Coprime l := (hl.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt dpos (by omega))).symm
    have ds : d∣2 := co.dvd_of_dvd_mul_left dd
    have pp : (b:ZMod r)^2=1 := orderOf_dvd_iff_pow_eq_one.mp ds
    obtain ⟨s,h⟩ := hodd
    rw [h,pow_succ,pow_mul,pp,one_pow,one_mul] at zp
    have zr : ((b+1:ℕ):ZMod r)=0 := by push_cast; linear_combination zp
    exact rnq ((Nat.prime_dvd_prime_iff_eq hr hq).mp ((ZMod.natCast_eq_zero_iff _ _).mp zr))
  exact ⟨r,hr,bigr,hrn⟩

#print axioms large_prime_of_prime_succ
end BinarySeed
