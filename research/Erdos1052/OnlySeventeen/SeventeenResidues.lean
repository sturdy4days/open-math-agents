import SeedBad

/-! The simple prime eleven determines two exponent classes when seventeen
is the second repeated odd prime. -/
namespace PrimeCore
open CoreTwoFive

private theorem reduce_exp {b m t : ℕ} (cycle : b^t ≡ 1 [MOD m]) (n : ℕ) :
    b^n ≡ b^(n%t) [MOD m] := by
  have e := (cycle.pow (n/t)).mul_right (b^(n%t))
  simpa only [one_pow,one_mul,←pow_mul,←pow_add,Nat.div_add_mod] using e

theorem seventeen_residues {a f : ℕ} {S : Finset ℕ} (h : Kernel a 17 f S)
    (mem : 11∈S) : a%8=4 ∧ f%4=0 := by
  have use3 := ledger_three h
  have use5 := ledger_five h
  have member := spend_member (q:=3) mem
  have elev : val 3 (11+1)=1 := by decide +kernel
  have ea : Even a := by
    by_contra none
    have sp := odd_three_donor 2 a (by decide) (Nat.not_even_iff_odd.mp none)
    omega
  have ef : Even f := by
    by_contra none
    have sp := odd_three_donor 17 f (by decide) (Nat.not_even_iff_odd.mp none)
    omega
  have dv := (even_seed_when_eleven h ea mem).2
  have re := (reduce_exp (show 2^8 ≡ 1 [MOD 17] by decide) a).add_right 1
  have zero : 17∣2^(a%8)+1 := (Nat.modEq_zero_iff_dvd.mp (re.symm.trans (Nat.modEq_zero_iff_dvd.mpr dv)))
  constructor
  · generalize he : a%8=r at zero ⊢
    have lt : r<8 := he ▸ Nat.mod_lt _ (by decide)
    interval_cases r <;> first | rfl | contradiction
  · have two : f%2=0 := Nat.even_iff.mp ef
    by_contra ne
    have rem : f%4=2 := by omega
    have mod := (reduce_exp (show 17^4 ≡ 1 [MOD 5] by decide) f).add_right 1
    rw [rem] at mod
    have vd : 5∣17^f+1 := Nat.modEq_zero_iff_dvd.mp (mod.trans (by decide))
    have val5 : 0<val 5 (17^f+1) := (show Nat.Prime 5 by decide).factorization_pos_of_dvd
      (by positivity) vd
    omega

#print axioms seventeen_residues
end PrimeCore
