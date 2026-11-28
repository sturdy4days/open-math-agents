import E19Parents
import ResidualBudget

/-! # A residual factorization and exact budgets for the registered 3^19 case -/
namespace UnitaryForest
open Finset
open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

-- The following three helpers specialize the registered singleton reduction.
theorem two_dvd_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : 2 ∣ n := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hprod := prod_eq_two_mul h
  by_contra h2
  have hev : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun e => h2 (e ▸ Nat.dvd_of_mem_primeFactors hp)
    have hpo : Odd p := hpp.odd_of_ne_two hp2
    have := (hpo.pow (n := n.factorization p)).add_one
    rw [add_comm]
    exact even_iff_two_dvd.mp this
  have h2k : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hev
  have hcard : n.primeFactors.card ≤ 1 := by
    by_contra hc
    have h4 : 2 ^ 2 ∣ 2 * n := (pow_dvd_pow 2 (by omega)).trans h2k
    norm_num at h4
    omega
  rcases Nat.lt_or_ge n.primeFactors.card 1 with hc | hc
  · have h0 : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    have hself := prod_primeFactors_pow_self hn0
    rw [h0, Finset.prod_empty] at hprod hself
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : n.primeFactors.card = 1)
    have hself := prod_primeFactors_pow_self hn0
    rw [hp, Finset.prod_singleton] at hprod hself
    have h1 : n = 1 := by omega
    rw [h1] at hp
    simp at hp

theorem filter_mem_singleton {n z : ℕ} (hz : z ∈ n.primeFactors) (hz2 : z ≠ 2) :
    (n.primeFactors.erase 2).filter (fun r => r ∈ ({z} : Finset ℕ)) = {z} := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro ⟨-, rfl⟩
    rfl
  · rintro rfl
    exact ⟨⟨hz2, hz⟩, rfl⟩

theorem kernel_balance_one {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z ∈ n.primeFactors)
    (hz2 : z ≠ 2) (hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1) :
    (∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), p.Prime ∧ p ≠ 2) ∧
    (2 ^ n.factorization 2 + 1) * (1 + z ^ n.factorization z) *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), (p + 1) =
      2 ^ (n.factorization 2 + 1) * z ^ n.factorization z *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), p := by
  have h2 := two_dvd_of_isUnitaryPerfect h
  have hs' : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ ({z} : Finset ℕ) → n.factorization r = 1 :=
    fun r hr hr2 hrN => hs r hr hr2 (fun e => hrN (Finset.mem_singleton.mpr e))
  have E := kernel_balance (N := {z}) h h2 hs'
  rw [filter_mem_singleton hz hz2, Finset.prod_singleton, Finset.prod_singleton] at E
  refine ⟨fun p hp => ?_, E⟩
  have h1 := (Finset.mem_filter.mp hp).1
  exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩

set_option maxRecDepth 10000 in
theorem mandatory_seed {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^19)*(∏ p ∈ P, (p+1))=2^(a+1)*3^19*(∏ p ∈ P,p)) :
    forced ⊆ P := by
  have only : ∀ c : ℕ, c.Prime → c ∣ 3^19 → c ∈ ({3}:Finset ℕ) :=
    fun c hc hd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨down,_,_,_,_,_,seed,_⟩ := facts hP only E
  have r2851 : 2851 ∈ P := seed 2851 (by norm_num) (by decide) (by decide) (by decide)
  have r101917 : 101917 ∈ P := seed 101917 (by norm_num) (by decide) (by decide) (by decide)
  have r23 : 23 ∈ P := down 23 (by norm_num) (by decide) (by decide) 2851 r2851 (by decide)
  have r31 : 31 ∈ P := down 31 (by norm_num) (by decide) (by decide) 2851 r2851 (by decide)
  have r131 : 131 ∈ P := down 131 (by norm_num) (by decide) (by decide) 101917 r101917 (by decide)
  have r389 : 389 ∈ P := down 389 (by norm_num) (by decide) (by decide) 101917 r101917 (by decide)
  have r11 : 11 ∈ P := down 11 (by norm_num) (by decide) (by decide) 131 r131 (by decide)
  have r5 : 5 ∈ P := down 5 (by norm_num) (by decide) (by decide) 389 r389 (by decide)
  have r13 : 13 ∈ P := down 13 (by norm_num) (by decide) (by decide) 389 r389 (by decide)
  have r7 : 7 ∈ P := down 7 (by norm_num) (by decide) (by decide) 13 r13 (by decide)
  intro p hp
  simp only [forced,mem_insert,mem_singleton] at hp
  rcases hp with h|h|h|h|h|h|h|h|h|h <;> subst p <;> assumption

def residual (n : ℕ) : Finset ℕ := ((n.primeFactors.erase 2).erase 3) \ forced

theorem registered_residual {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2∣n ↔ p=3) (e : n.factorization 3=19) :
    22 ≤ padicValNat 2 n ∧
    (2^(padicValNat 2 n)+1).factorization 3 + (∑ p ∈ residual n, (p+1).factorization 3) = 14 ∧
    (∏ p ∈ residual n, ((p+1:ℚ)/p)) =
      (3^14:ℚ)*2^(padicValNat 2 n)/(2^22*(2^(padicValNat 2 n)+1)) := by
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
  obtain ⟨ps,E⟩ := kernel_balance_one hn h3 (by decide) single
  rw [e] at E
  let P := (n.primeFactors.erase 2).filter fun r => ¬r ∈ ({3}:Finset ℕ)
  have eqP : P = (n.primeFactors.erase 2).erase 3 := by ext x; simp [P,and_comm]
  have qeq : P \ forced = residual n := by rw [eqP]; rfl
  have R := residual_equation (mandatory_seed ps E) E
  change 2^22*(2^n.factorization 2+1)*(∏ p ∈ P\forced, (p+1)) =
    2^n.factorization 2*3^14*(∏ p ∈ P\forced, p) at R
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
    (repeatOdd : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2∣n ↔ p=3) (e : n.factorization 3=19) :
    (3^14:ℚ)/(2^22+1) ≤ ∏ p ∈ residual n, ((p+1:ℚ)/p) := by
  obtain ⟨age,_,prodEq⟩ := registered_residual hn repeatOdd e
  rw [prodEq]
  have h : (2:ℚ)^22 ≤ 2^(padicValNat 2 n) := pow_le_pow_right₀ (by norm_num) age
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  norm_num at h ⊢
  linarith

end UnitaryForest
