import SeventeenEleven

/-! The mod-eight binary seed obstructs seven small odd factors of its exponent. -/
namespace PrimeCore
open Finset CoreTwoFive

private theorem binary_divisor {a w k : ℕ} (res : a%(2*k)=k) (d : w∣2^k+1) : w∣2^a+1 := by
  obtain ⟨j,rfl⟩ : ∃ j,a=k*(2*j+1) := ⟨a/(2*k),by
    have h := Nat.div_add_mod a (2*k)
    rw [res] at h
    linarith⟩
  have mul := Odd.nat_add_dvd_pow_add_pow (2^k) 1 (n:=2*j+1) ⟨j,rfl⟩
  exact d.trans (by simpa [←pow_mul] using mul)

private theorem no_five_succ {a f p : ℕ} {S : Finset ℕ} (h : Kernel a 17 f S)
    (m : p∈S) (d : 5∣p+1) : False := by
  have e := ledger_five h
  have s := spend_member (q:=5) m
  have p : 0<val 5 (p+1) := (show Nat.Prime 5 by decide).factorization_pos_of_dvd (by omega) d
  omega

private theorem no_second {a f p : ℕ} {S : Finset ℕ} (h : Kernel a 17 f S)
    (elev : 11∈S) (m : p∈S) (ne : p≠11) (res : p%3=2) : False := by
  have v := spend_member (q:=3) (mem_erase.mpr ⟨ne,m⟩ : p∈S.erase 11)
  have t := add_sum_erase S (fun p => val 3 (p+1)) elev
  change val 3 (11+1) + spend 3 (S.erase 11) = spend 3 S at t
  have one : val 3 (11+1)=1 := by decide +kernel
  have b : 0<val 3 (p+1) := Nat.prime_three.factorization_pos_of_dvd (by omega) (by omega)
  have ledger := ledger_three h
  omega

theorem seven_binary_exclusions {a f : ℕ} {S : Finset ℕ} (h : Kernel a 17 f S)
    (elev : 11∈S) : ¬3∣a ∧ ¬5∣a ∧ ¬7∣a ∧ ¬11∣a ∧ ¬13∣a ∧ ¬17∣a ∧ ¬19∣a := by
  have residue := (seventeen_residues h elev).1
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro div
    have mem := forced_seed h (by norm_num : Nat.Prime 241) (by decide) (by decide)
      (binary_divisor (k:=12) (by omega) (by decide +kernel))
    have sp := spend_member (q:=11) mem
    have v : val 11 (241+1)=2 := by decide +kernel
    have e := ledger_ordinary h (by decide : 5<11) (by decide)
    rw [if_pos elev] at e
    omega
  · intro div
    have mem := forced_seed h (by norm_num : Nat.Prime 61681) (by decide) (by decide)
      (binary_divisor (k:=20) (by omega) (by decide +kernel))
    have mem := forced_successor h mem (by norm_num : Nat.Prime 30841) (by decide) (by decide) (by decide)
    have mem := forced_successor h mem (by norm_num : Nat.Prime 2203) (by decide) (by decide) (by decide)
    have mem := forced_successor h mem (by norm_num : Nat.Prime 19) (by decide) (by decide) (by decide)
    exact no_five_succ h mem (by decide)
  · intro div
    have mem := forced_seed h (by norm_num : Nat.Prime 15790321) (by decide) (by decide)
      (binary_divisor (k:=28) (by omega) (by decide +kernel))
    have mem := forced_successor h mem (by norm_num : Nat.Prime 1361) (by decide) (by decide) (by decide)
    exact no_second h elev mem (by decide) (by decide)
  · intro div
    have mem := forced_seed h (by norm_num : Nat.Prime 353) (by decide) (by decide)
      (binary_divisor (k:=44) (by omega) (by decide +kernel))
    exact no_second h elev mem (by decide) (by decide)
  · intro div
    have mem := forced_seed h (by norm_num : Nat.Prime 858001) (by decide) (by decide)
      (binary_divisor (k:=52) (by omega) (by decide +kernel))
    have mem := forced_successor h mem (by norm_num : Nat.Prime 19) (by decide) (by decide) (by decide)
    exact no_five_succ h mem (by decide)
  · intro div
    have mem := forced_seed h (by norm_num : Nat.Prime 354689) (by decide) (by decide)
      (binary_divisor (k:=68) (by omega) (by decide +kernel))
    exact no_five_succ h mem (by decide)
  · intro div
    have mem := forced_seed h (by norm_num : Nat.Prime 1217) (by decide) (by decide)
      (binary_divisor (k:=76) (by omega) (by decide +kernel))
    exact no_second h elev mem (by decide) (by decide)

theorem binary_at_least_92 {a f : ℕ} {S : Finset ℕ} (h : Kernel a 17 f S)
    (hf : 2≤f) : 92≤a := by
  obtain ⟨lo,rem,_⟩ := PrimeAtlas.seventeen_exponents h hf
  obtain ⟨n3,n5,n7,n11,n13,n17,n19⟩ := seven_binary_exclusions h (PrimeAtlas.seventeen_eleven h hf)
  by_contra! small
  have all : (List.range 92).all (fun i => decide (12≤i → i%8=4 →
      3∣i ∨ 5∣i ∨ 7∣i ∨ 11∣i ∨ 13∣i ∨ 17∣i ∨ 19∣i)) = true := by decide +kernel
  have d := (of_decide_eq_true (List.all_eq_true.mp all a (List.mem_range.mpr small))) lo rem
  tauto

#print axioms binary_at_least_92
end PrimeCore
