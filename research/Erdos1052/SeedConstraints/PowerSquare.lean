import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! A common odd prime of an exponent and its power-plus-one must occur twice. -/

namespace BinarySeed

theorem lift_seed_square {r x : ℕ} (hr : r.Prime) (hr2 : 2<r) (hd : r∣x+1) :
    r^2 ∣ x^r+1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hx : ¬r∣x := fun d => hr.not_dvd_one (by simpa using Nat.dvd_sub hd d)
  have e := padicValNat.pow_add_pow (p:=r) (x:=x) (y:=1) (hr.odd_iff.mpr (by omega))
    hd hx (hr.odd_iff.mpr (by omega))
  rw [one_pow,padicValNat_self] at e
  have hp : 1 ≤ padicValNat r (x+1) := by
    apply (padicValNat_dvd_iff_le (by positivity)).mp
    simpa using hd
  exact (padicValNat_dvd_iff_le (by positivity)).mpr (by omega)

theorem repeated_exponent_factor {r x a : ℕ} (hr : r.Prime) (hr2 : 2<r)
    (ha : r∣a) (hx : r∣x^a+1) : r^2 ∣ x^a+1 := by
  obtain ⟨k,rfl⟩ := ha
  have : Fact r.Prime := ⟨hr⟩
  have eq : x^(r*k)+1 = (x^k)^r+1 := by rw [Nat.mul_comm r k,pow_mul]
  rw [eq] at hx ⊢
  apply lift_seed_square hr hr2
  have e := (ZMod.natCast_eq_zero_iff _ _).mpr hx
  push_cast at e
  have es : (((x:ZMod r)^k)^r) = (x:ZMod r)^k := ZMod.pow_card _
  rw [es] at e
  exact (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact e)

#print axioms lift_seed_square
#print axioms repeated_exponent_factor
end BinarySeed
