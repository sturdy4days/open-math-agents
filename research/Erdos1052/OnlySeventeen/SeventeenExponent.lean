import SeventeenResidues

/-! Divisibility chains at successive binary valuations of the repeated
seventeen exponent. -/
namespace PrimeCore
open Finset CoreTwoFive

private theorem odd_lift {x k f : ℕ} (res : f % (2*k)=k) : x^k+1 ∣ x^f+1 := by
  obtain ⟨j,rfl⟩ : ∃ j, f=k*(2*j+1) := ⟨f/(2*k), by
    have h := Nat.div_add_mod f (2*k)
    rw [res] at h
    linarith⟩
  have d := Odd.nat_add_dvd_pow_add_pow (x^k) 1 (n:=2*j+1) ⟨j,rfl⟩
  simpa [←pow_mul] using d

private theorem in_seventeen_seed {a f k p : ℕ} {S : Finset ℕ} (h : Kernel a 17 f S)
    (pr : p.Prime) (big : 5<p) (ne : p≠17) (fac : p∣17^k+1) (res : f%(2*k)=k) :
    p∈S := by
  by_contra no
  have d := fac.trans (odd_lift res)
  have v : 0<val p (17^f+1) := pr.factorization_pos_of_dvd (by positivity) d
  have e := ledger_ordinary h big ne
  rw [if_neg no] at e
  omega

private theorem no_five_succ {a f r : ℕ} {S : Finset ℕ} (h : Kernel a 17 f S)
    (m : r∈S) (d : 5∣r+1) : False := by
  have e := ledger_five h
  have s := spend_member (q:=5) m
  have p : 0<val 5 (r+1) := (show Nat.Prime 5 by decide).factorization_pos_of_dvd (by omega) d
  omega

private theorem no_second {a f r : ℕ} {S : Finset ℕ} (h : Kernel a 17 f S)
    (elev : 11∈S) (m : r∈S) (ne : r≠11) (res : r%3=2) : False := by
  have v := spend_member (q:=3) (mem_erase.mpr ⟨ne,m⟩ : r∈S.erase 11)
  have t := add_sum_erase S (fun p => val 3 (p+1)) elev
  change val 3 (11+1) + spend 3 (S.erase 11) = spend 3 S at t
  have one : val 3 (11+1)=1 := by decide +kernel
  have b : 0<val 3 (r+1) := Nat.prime_three.factorization_pos_of_dvd (by omega) (by omega)
  have ledger := ledger_three h
  omega

theorem seventeen_exponent_256 {a f : ℕ} {S : Finset ℕ} (h : Kernel a 17 f S)
    (elev : 11∈S) : 256∣f := by
  have m4 := (seventeen_residues h elev).2
  have m8 : f%8=0 := by
    by_contra ne
    have p := in_seventeen_seed h (by norm_num : Nat.Prime 41761) (by decide) (by decide)
      (k:=4) (by decide +kernel) (by omega)
    have next := forced_successor h p (by decide : Nat.Prime 19) (by decide) (by decide) (by decide)
    exact no_five_succ h next (by decide)
  have m16 : f%16=0 := by
    by_contra ne
    have p := in_seventeen_seed h (by norm_num : Nat.Prime 184417) (by decide) (by decide)
      (k:=8) (by decide +kernel) (by omega)
    have next := forced_successor h p (by decide : Nat.Prime 41) (by decide) (by decide) (by decide)
    exact no_second h elev next (by decide) (by decide)
  have m32 : f%32=0 := by
    by_contra ne
    have p := in_seventeen_seed h (by norm_num : Nat.Prime 257) (by decide) (by decide)
      (k:=16) (by decide +kernel) (by omega)
    exact no_second h elev p (by decide) (by decide)
  have m64 : f%64=0 := by
    by_contra ne
    have p := in_seventeen_seed h (by norm_num : Nat.Prime 1409) (by decide) (by decide)
      (k:=32) (by decide +kernel) (by omega)
    exact no_five_succ h p (by decide)
  have m128 : f%128=0 := by
    by_contra ne
    have p := in_seventeen_seed h (by norm_num : Nat.Prime 769) (by decide) (by decide)
      (k:=64) (by decide +kernel) (by omega)
    exact no_five_succ h p (by decide)
  apply Nat.dvd_of_mod_eq_zero
  by_contra ne
  have p := in_seventeen_seed h (by norm_num : Nat.Prime 3329) (by decide) (by decide)
    (k:=128) (by decide +kernel) (by omega)
  exact no_five_succ h p (by decide)

#print axioms seventeen_exponent_256
end PrimeCore
