import PriceEdges
import WalletBudget
import LargeExponent

/-! # Mandatory small divisors on the branch with one repeated odd prime. -/

namespace SevenForce
open Finset

/-- Any finite set of absent smooth-terminal primes tightens the ordinary
abundancy budget by the product of their table prices. -/
theorem omitted_budget {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (F : Finset (ℕ×ℕ)) (out : ∀ x∈F, ¬(gridValue x-1)∣n) :
    (∏ x∈F,wallet x) * (∏ p∈ordinary n,gain p) < 2478/1000 := by
  apply omitted_budget_of_edges unit rep _ F out
  intro p hp
  obtain ⟨hs,big⟩ := Finset.mem_filter.mp hp
  obtain ⟨pf,pgt⟩ := Finset.mem_filter.mp hs
  have prime := Nat.prime_of_mem_primeFactors pf
  have childPrime := Nat.prime_of_mem_primeFactors (child_mem big)
  have he : 2 ∣ p+1 := even_iff_two_dvd.mp ((prime.odd_of_ne_two (by omega)).add_one)
  have hc := (Nat.coprime_primes Nat.prime_two childPrime).mpr (by omega : 2 ≠ child p)
  exact price_edge prime pgt big (hc.mul_dvd_of_dvd_of_dvd he (Nat.dvd_of_mem_primeFactors (child_mem big)))

private theorem missing_cut {n a b : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (ha : a≤n.factorization 2) (hb : b≤n.factorization 3) (apos : 0<a) (bpos : 0<b)
    (F : Finset (ℕ×ℕ)) (certificate : component 2 a * component 3 b * (2478/1000) ≤ 2*(∏ x∈F,wallet x)) :
    ∃ x∈F, (gridValue x-1) ∣ n := by
  by_contra! none
  have h := omitted_budget unit rep F none
  have exactRatio := unitary_ratio unit rep (by omega) (by omega)
  have aU := component_upper Nat.prime_two ha
  have bU := component_upper Nat.prime_three hb
  have cpos (p k : ℕ) (hp : 0<p) : 0<component p k := by unfold component; positivity
  have gpos : 0≤∏ p∈ordinary n,gain p := by apply prod_nonneg; intro p hp; unfold gain; positivity
  have fpos : 0≤∏ x∈F,wallet x := prod_nonneg fun x _ => zero_le_one.trans (wallet_one x)
  have lc : component 2 (n.factorization 2)*component 3 (n.factorization 3) ≤ component 2 a * component 3 b :=
    mul_le_mul aU bU (cpos _ _ (by decide)).le (cpos _ _ (by decide)).le
  have hi := mul_lt_mul_of_pos_left h (mul_pos (cpos 2 a (by decide)) (cpos 3 b (by decide)))
  have inequality := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right lc fpos) gpos
  nlinarith [exactRatio, certificate, hi, inequality, mul_nonneg (sub_nonneg.mpr lc) (mul_nonneg fpos gpos)]

private theorem value5 : gridValue (0,1)-1 = 5 := by decide +kernel
private theorem value7 : gridValue (2,0)-1 = 7 := by decide +kernel
private theorem value11 : gridValue (1,1)-1 = 11 := by decide +kernel
private theorem value17 : gridValue (0,2)-1 = 17 := by decide +kernel
private theorem value23 : gridValue (2,1)-1 = 23 := by decide +kernel
private theorem value31 : gridValue (4,0)-1 = 31 := by decide +kernel
private theorem value47 : gridValue (3,1)-1 = 47 := by decide +kernel
private theorem value53 : gridValue (0,3)-1 = 53 := by decide +kernel

theorem five_of_four_seven {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (ha : 4≤n.factorization 2) (hb : 7≤n.factorization 3) : 5∣n := by
  have cert : component 2 4 * component 3 7 * (2478/1000) ≤ 2*wallet (0,1) := by decide +kernel
  obtain ⟨x,hx,hd⟩ := missing_cut unit rep ha hb (by decide) (by decide) {(0,1)} (by simpa using cert)
  simpa [Finset.mem_singleton.mp hx,value5] using hd

theorem five_of_five {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (ha : 5≤n.factorization 2) (hb : 5≤n.factorization 3) : 5∣n := by
  have cert : component 2 5 * component 3 5 * (2478/1000) ≤ 2*wallet (0,1) := by decide +kernel
  obtain ⟨x,hx,hd⟩ := missing_cut unit rep ha hb (by decide) (by decide) {(0,1)} (by simpa using cert)
  simpa [Finset.mem_singleton.mp hx,value5] using hd

theorem seven_of_eight_six {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (ha : 8≤n.factorization 2) (hb : 6≤n.factorization 3) : 7∣n := by
  have cert : component 2 8 * component 3 6 * (2478/1000) ≤ 2*wallet (2,0) := by decide +kernel
  obtain ⟨x,hx,hd⟩ := missing_cut unit rep ha hb (by decide) (by decide) {(2,0)} (by simpa using cert)
  simpa [Finset.mem_singleton.mp hx,value7] using hd

theorem seven_of_ten_five {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (ha : 10≤n.factorization 2) (hb : 5≤n.factorization 3) : 7∣n := by
  have cert : component 2 10 * component 3 5 * (2478/1000) ≤ 2*wallet (2,0) := by decide +kernel
  obtain ⟨x,hx,hd⟩ := missing_cut unit rep ha hb (by decide) (by decide) {(2,0)} (by simpa using cert)
  simpa [Finset.mem_singleton.mp hx,value7] using hd

theorem thirty_five_of_large_three {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (hb : 674≤n.factorization 3) : 35∣n := by
  have h := large_three_rank unit hb
  exact (show Nat.Coprime 5 7 by decide).mul_dvd_of_dvd_of_dvd
    (five_of_four_seven unit rep (by omega) (by omega)) (seven_of_eight_six unit rep (by omega) (by omega))

theorem forced_11or_17or_23 {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (ha : 10≤n.factorization 2) (hb : 10≤n.factorization 3) : 11∣n ∨ 17∣n ∨ 23∣n := by
  let F : Finset (ℕ×ℕ) := {(1,1), (0,2), (2,1)}
  have cert : component 2 10 * component 3 10 * (2478/1000) ≤ 2*(∏ x∈F,wallet x) := by decide +kernel
  have h := missing_cut unit rep ha hb (by decide) (by decide) F cert
  simpa [F,value11,value17,value23] using h

theorem forced_11or_17or_31 {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (ha : 10≤n.factorization 2) (hb : 10≤n.factorization 3) : 11∣n ∨ 17∣n ∨ 31∣n := by
  let F : Finset (ℕ×ℕ) := {(1,1), (0,2), (4,0)}
  have cert : component 2 10 * component 3 10 * (2478/1000) ≤ 2*(∏ x∈F,wallet x) := by decide +kernel
  have h := missing_cut unit rep ha hb (by decide) (by decide) F cert
  simpa [F,value11,value17,value31] using h

theorem forced_11or_17or_47 {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (ha : 10≤n.factorization 2) (hb : 10≤n.factorization 3) : 11∣n ∨ 17∣n ∨ 47∣n := by
  let F : Finset (ℕ×ℕ) := {(1,1), (0,2), (3,1)}
  have cert : component 2 10 * component 3 10 * (2478/1000) ≤ 2*(∏ x∈F,wallet x) := by decide +kernel
  have h := missing_cut unit rep ha hb (by decide) (by decide) F cert
  simpa [F,value11,value17,value47] using h

theorem forced_11or_17or_53 {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (ha : 10≤n.factorization 2) (hb : 10≤n.factorization 3) : 11∣n ∨ 17∣n ∨ 53∣n := by
  let F : Finset (ℕ×ℕ) := {(1,1), (0,2), (0,3)}
  have cert : component 2 10 * component 3 10 * (2478/1000) ≤ 2*(∏ x∈F,wallet x) := by decide +kernel
  have h := missing_cut unit rep ha hb (by decide) (by decide) F cert
  simpa [F,value11,value17,value53] using h

theorem forced_11or_23or_31 {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (ha : 10≤n.factorization 2) (hb : 10≤n.factorization 3) : 11∣n ∨ 23∣n ∨ 31∣n := by
  let F : Finset (ℕ×ℕ) := {(1,1), (2,1), (4,0)}
  have cert : component 2 10 * component 3 10 * (2478/1000) ≤ 2*(∏ x∈F,wallet x) := by decide +kernel
  have h := missing_cut unit rep ha hb (by decide) (by decide) F cert
  simpa [F,value11,value23,value31] using h

end SevenForce
