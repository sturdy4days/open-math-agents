import E19Model
import ElevenBudget

/-! Residual prime-factor constraints for the branch with sole repeated odd prime 3¹¹. -/
namespace ElevenForest
open Finset
open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

set_option maxRecDepth 10000 in
theorem mandatory_seed {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1))=2^(a+1)*3^11*(∏ p ∈ P,p)) :
    forced ⊆ P := by
  have only : ∀ c : ℕ, c.Prime → c ∣ 3^11 → c ∈ ({3}:Finset ℕ) :=
    fun c hc hd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨down,_,_,_,_,_,seed,_⟩ := facts hP only E
  have r67 : 67 ∈ P := seed 67 (by norm_num) (by decide) (by decide) (by decide)
  have r661 : 661 ∈ P := seed 661 (by norm_num) (by decide) (by decide) (by decide)
  have r17 : 17 ∈ P := down 17 (by norm_num) (by decide) (by decide) 67 r67 (by decide)
  have r331 : 331 ∈ P := down 331 (by norm_num) (by decide) (by decide) 661 r661 (by decide)
  have r83 : 83 ∈ P := down 83 (by norm_num) (by decide) (by decide) 331 r331 (by decide)
  have r7 : 7 ∈ P := down 7 (by norm_num) (by decide) (by decide) 83 r83 (by decide)
  intro p hp
  simp only [forced,mem_insert,mem_singleton] at hp
  rcases hp with h|h|h|h|h|h <;> subst p <;> assumption

def residual (n : ℕ) : Finset ℕ := ((n.primeFactors.erase 2).erase 3) \ forced

theorem registered_residual {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2∣n ↔ p=3) (e : n.factorization 3=11) :
    12 ≤ padicValNat 2 n ∧
    (2^(padicValNat 2 n)+1).factorization 3 + (∑ p ∈ residual n, (p+1).factorization 3) = 8 ∧
    (∏ p ∈ residual n, ((p+1:ℚ)/p)) =
      (3^8:ℚ)*2^(padicValNat 2 n)/(2^12*(2^(padicValNat 2 n)+1)) := by
  have nz : n ≠ 0 := hn.2.ne'
  have single : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr h2 h3
    have hp := Nat.prime_of_mem_primeFactors hr
    have pos := hp.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hr)
    have lt : ¬2 ≤ n.factorization r := fun h => h3 ((repeatOdd r).mp
      ⟨hp,h2,(hp.pow_dvd_iff_le_factorization nz).mpr h⟩)
    omega
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),nz⟩
  obtain ⟨ps,E⟩ := UnitaryForest.kernel_balance_one hn h3 (by decide) single
  rw [e] at E
  let P := (n.primeFactors.erase 2).filter fun r => ¬r ∈ ({3}:Finset ℕ)
  have eqP : P = (n.primeFactors.erase 2).erase 3 := by ext x; simp [P,and_comm]
  have qeq : P \ forced = residual n := by rw [eqP]; rfl
  have R := residual_equation (mandatory_seed ps E) E
  change 2^12*(2^n.factorization 2+1)*(∏ p ∈ P\forced, (p+1)) =
    2^n.factorization 2*3^8*(∏ p ∈ P\forced, p) at R
  rw [qeq] at R
  have hp {p : ℕ} (h : p ∈ residual n) : p ∈ n.primeFactors :=
    mem_of_mem_erase (mem_of_mem_erase (mem_sdiff.mp h).1)
  have prime : ∀ p ∈ residual n, p.Prime := fun _ h => Nat.prime_of_mem_primeFactors (hp h)
  have htwo : 2 ∉ residual n := by simp [residual]
  have hthree : 3 ∉ residual n := by simp [residual]
  have b := residual_valuations prime htwo hthree R
  have u := residual_abundancy (fun p h => (prime p h).pos) R
  rw [←Nat.factorization_def n Nat.prime_two]
  exact ⟨b.1,b.2,u⟩

theorem registered_threshold {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2∣n ↔ p=3) (e : n.factorization 3=11) :
    (3^8:ℚ)/(2^12+1) ≤ ∏ p ∈ residual n, ((p+1:ℚ)/p) := by
  obtain ⟨age,_,prodEq⟩ := registered_residual hn repeatOdd e
  rw [prodEq]
  have h : (2:ℚ)^12 ≤ 2^(padicValNat 2 n) := pow_le_pow_right₀ (by norm_num) age
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  norm_num at h ⊢
  linarith

theorem registered_seed_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2∣n ↔ p=3) (e : n.factorization 3=11)
    (big : padicValNat 2 n % 1048576 = 0) :
    60 ≤ padicValNat 2 n ∧ (∑ p ∈ residual n, (p+1).factorization 3) = 8 := by
  obtain ⟨age,budget,_⟩ := registered_residual hn repeatOdd e
  have ev : 2 ∣ padicValNat 2 n := by omega
  obtain ⟨k,hk⟩ := ev
  have rem : (2^(padicValNat 2 n)+1) % 3 = 2 := by
    rw [hk,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  have none : ¬3 ∣ (2^(padicValNat 2 n)+1) := fun h => by
    have zero := Nat.mod_eq_zero_of_dvd h
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd none] at budget
  omega

end ElevenForest
