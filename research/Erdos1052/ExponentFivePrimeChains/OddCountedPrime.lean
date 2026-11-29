import ActualRough

/-! An odd-exponent family passes even the strongest residue-two budget
(zero) and forces a counted non-Mersenne prime whose shift collides at 61. -/
set_option maxRecDepth 16384
set_option exponentiation.threshold 5000

namespace Core243Sieve
open Finset

theorem counted8539 : Nat.Prime 8539 ∧ 8539 % 12 = 7 ∧ 8539+1 = 4*5*7*61 ∧
    8539+1 ≠ 2^((8539+1 : ℕ).factorization 2) := by
  refine ⟨by norm_num, by decide, by decide, ?_⟩
  intro eq
  have five : 5∣(8539+1 : ℕ) := by decide
  rw [eq] at five
  exact (by decide : ¬ 5∣2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow five)

private theorem seed8539 : 8539 ∣ 2^4269+1 := by
  have : Fact (Nat.Prime 8539) := ⟨counted8539.1⟩
  have s : legendreSym 8539 2 = -1 := by
    rw [legendreSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight]
    decide
  have h := legendreSym.eq_pow 8539 (2:ℤ)
  rw [s] at h
  apply (ZMod.natCast_eq_zero_iff _ 8539).mp
  push_cast
  change (-1 : ZMod 8539) = 2^4269 at h
  linear_combination -h

private theorem avoid {w d : ℕ} (nd : ¬d∣w) : w%(2*d)≠d := by
  intro r
  have h := Nat.div_add_mod w (2*d)
  rw [r] at h
  exact nd ⟨2*(w/(2*d))+1,h.symm.trans (by ring)⟩

theorem odd_counted_exponents {r : ℕ} (prime : r.Prime) (large : 257<r)
    (res : r%3=1) (k : ℕ) :
    let a := 4269*r^k
    Odd a ∧ (a.primeFactors.filter (fun p=>p%3=2))=∅ ∧ registeredSieve a ∧
      8539∣2^a+1 ∧ ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → CorePath243.Sole n →
        n.factorization 3=5 → padicValNat 2 n≠a := by
  let a := 4269*r^k
  have odd := prime.odd_of_ne_two (by omega)
  have oa : Odd a := (by decide : Odd 4269).mul (odd.pow)
  have base : 4269≤a := Nat.le_mul_of_pos_right _ (pow_pos prime.pos _)
  have f : a=3*(1423*r^k) := by dsimp [a];ring
  have bp : Nat.Prime 1423 := by norm_num
  have empty : (a.primeFactors.filter (fun p=>p%3=2))=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p m
    obtain ⟨member,pmod⟩ := mem_filter.mp m
    have pp := Nat.prime_of_mem_primeFactors member
    have dvd := Nat.dvd_of_mem_primeFactors member
    rw [f] at dvd
    rcases pp.dvd_mul.mp dvd with d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp d
      omega
    rcases pp.dvd_mul.mp d with d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq pp bp).mp d
      omega
    · have eq := (Nat.prime_dvd_prime_iff_eq pp prime).mp (pp.dvd_of_dvd_pow d)
      omega
  have sieve : registeredSieve a := by
    refine ⟨by omega,?_,?_,by simp [empty]⟩
    · intro d dl du _
      apply avoid
      intro dvd
      have one : d.Coprime 1423 := (bp.coprime_iff_not_dvd.mpr (fun h =>
        (by omega : ¬1423≤d) (Nat.le_of_dvd (by omega) h))).symm
      have two : d.Coprime r := (prime.coprime_iff_not_dvd.mpr (fun h =>
        (by omega : ¬r≤d) (Nat.le_of_dvd (by omega) h))).symm
      have co := one.mul_right (two.pow_right k)
      rw [f] at dvd
      have d3 := co.dvd_of_dvd_mul_right dvd
      have := Nat.le_of_dvd (by decide : 0<3) d3
      omega
    · intro d hm
      have tab : ∀d∈({512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288} : Finset ℕ),
          2∣d := by decide +kernel
      exact avoid (fun dA => oa.not_two_dvd_nat ((tab d hm).trans dA))
  have seed : 8539 ∣ 2^a+1 := by
    have d := seed8539
    change 8539∣2^(4269*r^k)+1
    rw [pow_mul]
    simpa using d.trans ((odd.pow (n:=k)).nat_add_dvd_pow_add_pow (2^4269) 1)
  exact ⟨oa,empty,sieve,seed,fun n unit sole e =>
    no_actual_of_collision counted8539.1 (by decide) (by decide) seed unit sole e⟩

end Core243Sieve
#print axioms Core243Sieve.odd_counted_exponents
