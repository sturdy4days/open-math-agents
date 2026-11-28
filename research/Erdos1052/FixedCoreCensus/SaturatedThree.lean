import No343
import SeedBudget

/-!
# A spare core valuation is required at a binary seed prime

If the odd-core supply and a forced set have accounted for the entire
allowed valuation at three, the binary seed must be two modulo three. Each seed prime in that
residue class must divide the core and have spare valuation there.
-/

namespace FixedCore.SaturatedThree

open Families
open OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052

theorem supply_ne_zero (c : ℕ) (F : Finset ℕ) : supply c F ≠ 0 :=
  mul_ne_zero (sigma_pos c).ne' (Finset.prod_ne_zero_iff.mpr (fun p _ => by omega))

theorem seed_uses_one {a c p : ℕ} {F S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (bal : Balanced c a S) (pr : ∀ n ∈ S, n.Prime ∧ ¬n ∣ 2^a*c)
    (sub : F ⊆ S) (hp : p.Prime) (p2 : p≠2) (pd : p ∣ 2^a+1) :
    (supply c F).factorization p < if p∣c then c.factorization p else 1 := by
  have bound := seeded_allowance ha hc pd bal pr sub p2
  rw [seeded,Nat.factorization_mul hp.ne_zero (supply_ne_zero c F),Finsupp.add_apply,
    hp.factorization, Finsupp.single_eq_same] at bound
  omega

theorem binary_residue {a c : ℕ} {F S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (bal : Balanced c a S) (pr : ∀ n ∈ S, n.Prime ∧ ¬n ∣ 2^a*c) (sub : F ⊆ S)
    (sat : (supply c F).factorization 3 = if 3∣c then c.factorization 3 else 1) : (2^a+1)%3=2 := by
  have no3 : ¬3 ∣ 2^a+1 := by
    intro d
    have less := seed_uses_one ha hc bal pr sub (by decide : Nat.Prime 3) (by decide) d
    omega
  have no3pow : ¬ (3:ℕ) ∣ 2^a := fun d => by
    have := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) d
    omega
  omega

theorem spare_for_every {a c p : ℕ} {F S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (bal : Balanced c a S) (pr : ∀ n ∈ S, n.Prime ∧ ¬n ∣ 2^a*c) (sub : F ⊆ S)
    (sat : (supply c F).factorization 3 = if 3∣c then c.factorization 3 else 1) (fed : ∀ x ∈ F, x ∣ supply c F)
    (hp : p.Prime) (pd : p ∣ 2^a+1) (pc : p%3=2) :
    p ∣ c ∧ (supply c F).factorization p < c.factorization p := by
  have twoPow : (2:ℕ) ∣ 2^a := dvd_pow_self 2 ha.ne'
  have p2 : p≠2 := by rintro rfl; omega
  have strict := seed_uses_one ha hc bal pr sub hp p2 pd
  have core : p ∣ c := by
    by_contra out
    rw [if_neg out] at strict
    have mem := No343.seed_member ha hc bal pr hp p2 out pd
    by_cases old : p ∈ F
    · have pos := hp.factorization_pos_of_dvd (supply_ne_zero c F) (fed p old)
      omega
    · have ins : insert p F ⊆ S := Finset.insert_subset_iff.mpr ⟨mem,sub⟩
      have bound := allowance hc bal pr ins (by decide : (3:ℕ)≠2)
      have extend : supply c (insert p F) = (supply c F)*(1+p) := by
        simp [supply,Finset.prod_insert old,mul_comm,mul_left_comm]
      rw [extend,Nat.factorization_mul (supply_ne_zero c F) (by omega),Finsupp.add_apply] at bound
      have pos := Nat.Prime.factorization_pos_of_dvd (by decide : Nat.Prime 3)
        (show 1+p≠0 by omega) (show 3 ∣ 1+p by omega)
      omega
  exact ⟨core, by simpa [core] using strict⟩

/-- The seed has an odd prime that consumes a spare factor from the fixed core.
This applies to any forced subset with a recorded source for each of its members. -/
theorem exists_spare_seed {a c : ℕ} {F S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (bal : Balanced c a S) (pr : ∀ n ∈ S, n.Prime ∧ ¬n ∣ 2^a*c) (sub : F ⊆ S)
    (sat : (supply c F).factorization 3 = if 3∣c then c.factorization 3 else 1) (fed : ∀ x ∈ F, x ∣ supply c F) :
    Even a ∧ ∃ p, p.Prime ∧ p%3=2 ∧ p∣2^a+1 ∧ p∣c ∧ (supply c F).factorization p < c.factorization p := by
  have mod₃ := binary_residue ha hc bal pr sub sat
  have even : Even a := by
    rcases Nat.even_or_odd a with h|h
    · exact h
    · have d : 3 ∣ 2^a+1 := by simpa using h.nat_add_dvd_pow_add_pow 2 1
      omega
  obtain ⟨p,hp,pd,pc⟩ := exists_prime_mod3 _ mod₃
  exact ⟨even,p,hp,pc,pd,spare_for_every ha hc bal pr sub sat fed hp pd pc⟩

/-- The original squarefree-three formulation follows from the general valuation allowance. -/
theorem exists_spare_outside_three {a c : ℕ} {F S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (bal : Balanced c a S) (pr : ∀ n ∈ S, n.Prime ∧ ¬n ∣ 2^a*c) (sub : F ⊆ S)
    (c3 : ¬3 ∣ c) (K3 : 3 ∣ supply c F) (fed : ∀ x ∈ F, x ∣ supply c F) :
    Even a ∧ ∃ p, p.Prime ∧ p%3=2 ∧ p∣2^a+1 ∧ p∣c ∧ (supply c F).factorization p < c.factorization p := by
  apply exists_spare_seed ha hc bal pr sub _ fed
  rw [if_neg c3]
  have hi := allowance hc bal pr sub (by decide : (3:ℕ)≠2)
  rw [if_neg c3] at hi
  have pos := Nat.Prime.factorization_pos_of_dvd (by decide : Nat.Prime 3) (supply_ne_zero c F) K3
  omega

/-- Every vertex accumulated by the core closure has an earlier supply source. -/
theorem closure_fed (c k : ℕ) : ∀ x ∈ closure c k, x ∣ supply c (closure c k) := by
  induction k with
  | zero => simp [closure]
  | succ k ih =>
    let F := closure c k
    have grows : F ⊆ extend c F := Finset.subset_union_left
    have d : supply c F ∣ supply c (extend c F) :=
      Nat.mul_dvd_mul (dvd_refl (sigma c)) (Finset.prod_dvd_prod_of_subset F (extend c F) (fun x => 1+x) grows)
    intro x hx
    apply Dvd.dvd.trans _ d
    rcases Finset.mem_union.mp hx with h|h
    · exact ih x h
    · exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1

/-- The fixed core alone determines the finite set of seed-prime candidates. -/
theorem closure_spare_seed {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (bal : Balanced c a S) (pr : ∀ n ∈ S, n.Prime ∧ ¬n ∣ 2^a*c) (k : ℕ)
    (sat : (supply c (closure c k)).factorization 3 = if 3∣c then c.factorization 3 else 1) :
    Even a ∧ ∃ p, p.Prime ∧ p%3=2 ∧ p∣2^a+1 ∧ p∣c ∧
      (supply c (closure c k)).factorization p < c.factorization p :=
  exists_spare_seed ha hc bal pr (closure_subset hc bal pr k) sat (closure_fed c k)

#print axioms closure_fed
#print axioms closure_spare_seed
#print axioms exists_spare_seed
#print axioms spare_for_every
end FixedCore.SaturatedThree
