import SimpleClosure

/-! Sieve for a simple prime supplying a square of 3967. -/
namespace RepeatedSuppliers
open Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem coefficient_table :
    ((range 2048).filter (fun k : ℕ => 0 < k ∧ k%2=0 ∧ k%3=2 ∧
      k.primeFactors ⊆ ({2,31,223,607}:Finset ℕ))) =
    ({2,8,32,62,128,248,446,512,992,1214,1784,1922}:Finset ℕ) := by decide +kernel

private theorem prime_coefficient {p k : ℕ} (pp : p.Prime)
    (hk : k∈({2,8,32,62,128,248,446,512,992,1214,1784,1922}:Finset ℕ)) (eqn : p+1=k*3967^2) : k=992 := by
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exfalso
    have ep : p = 31474177 := by omega
    subst p
    exact (Nat.not_prime_of_dvd_of_ne (m:=7) (by decide) (by decide) (by decide)) pp
  · exfalso
    have ep : p = 125896711 := by omega
    subst p
    exact (Nat.not_prime_of_dvd_of_ne (m:=281) (by decide) (by decide) (by decide)) pp
  · exfalso
    have ep : p = 503586847 := by omega
    subst p
    exact (Nat.not_prime_of_dvd_of_ne (m:=31) (by decide) (by decide) (by decide)) pp
  · exfalso
    have ep : p = 975699517 := by omega
    subst p
    exact (Nat.not_prime_of_dvd_of_ne (m:=13) (by decide) (by decide) (by decide)) pp
  · exfalso
    have ep : p = 2014347391 := by omega
    subst p
    exact (Nat.not_prime_of_dvd_of_ne (m:=7) (by decide) (by decide) (by decide)) pp
  · exfalso
    have ep : p = 3902798071 := by omega
    subst p
    exact (Nat.not_prime_of_dvd_of_ne (m:=593) (by decide) (by decide) (by decide)) pp
  · exfalso
    have ep : p = 7018741693 := by omega
    subst p
    exact (Nat.not_prime_of_dvd_of_ne (m:=43) (by decide) (by decide) (by decide)) pp
  · exfalso
    have ep : p = 8057389567 := by omega
    subst p
    exact (Nat.not_prime_of_dvd_of_ne (m:=79) (by decide) (by decide) (by decide)) pp
  · rfl
  · exfalso
    have ep : p = 19104826045 := by omega
    subst p
    exact (Nat.not_prime_of_dvd_of_ne (m:=5) (by decide) (by decide) (by decide)) pp
  · exfalso
    have ep : p = 28074966775 := by omega
    subst p
    exact (Nat.not_prime_of_dvd_of_ne (m:=5) (by decide) (by decide) (by decide)) pp
  · exfalso
    have ep : p = 30246685057 := by omega
    subst p
    exact (Nat.not_prime_of_dvd_of_ne (m:=223) (by decide) (by decide) (by decide)) pp

set_option maxHeartbeats 2000000 in
theorem simple_square_cutoff {n p : ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (pm : p∈n.primeFactors) (one : n.factorization p=1)
    (low : ∀r∈n.primeFactors, r<2048 → r∈({2,3,5,7,19,31,223,607}:Finset ℕ))
    (occupied : ∀r∈({3,5,7,19}:Finset ℕ), ¬r∣p+1)
    (square : 3967^2 ∣ p+1) : p=15611192287 ∨ 32229558271 ≤ p := by
  by_cases big : 32229558271 ≤ p
  · exact Or.inr big
  left
  have lower : 3967^2 ≤ p+1 := Nat.le_of_dvd (Nat.succ_pos p) square
  obtain ⟨k,eqn⟩ := square
  rw [Nat.mul_comm] at eqn
  have pp := Nat.prime_of_mem_primeFactors pm
  have pos : 0<k := by clear * - eqn; omega
  have small : k<2048 := by clear * - eqn big; omega
  have ne2 : p≠2 := by clear * - lower; omega
  have odd := pp.odd_of_ne_two ne2
  have c2 := congrArg (fun t:ℕ => t%2) eqn
  simp only [Nat.mul_mod k, (by decide : 3967^2%2=1), Nat.mul_one, Nat.mod_mod] at c2
  have evenK : k%2=0 := by
    have hp2 := Nat.odd_iff.mp odd
    change (p+1)%2=k%2 at c2
    clear * - c2 hp2
    omega
  have three := occupied 3 (by decide)
  have ne3 : 3 ≠ p := by clear * - lower; omega
  have noDivP : ¬3 ∣ p := fun h => ne3
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp h)
  have c3 := congrArg (fun t:ℕ => t%3) eqn
  simp only [Nat.mul_mod k, (by decide : 3967^2%3=1), Nat.mul_one, Nat.mod_mod] at c3
  have mod3 : k%3=2 := by
    change (p+1)%3=k%3 at c3
    clear * - c3 three noDivP
    omega
  have supported : k.primeFactors⊆({2,31,223,607}:Finset ℕ) := by
    intro r rm
    have rp := Nat.prime_of_mem_primeFactors rm
    have dk := Nat.dvd_of_mem_primeFactors rm
    have dp : r ∣ p+1 := eqn ▸ (dvd_mul_of_dvd_left dk _)
    by_cases two : r=2
    · simp [two]
    have support := low r (ThickSource.simple_shift_mem up pm one rp two dp)
      (lt_of_le_of_lt (Nat.le_of_dvd pos dk) small)
    have fresh : r∉({3,5,7,19}:Finset ℕ) := fun used => occupied r used dp
    simp only [mem_insert,mem_singleton] at support fresh ⊢
    tauto
  have in_table : k∈((range 2048).filter (fun t : ℕ => 0<t ∧ t%2=0 ∧ t%3=2 ∧ t.primeFactors ⊆ ({2,31,223,607}:Finset ℕ))) := mem_filter.mpr ⟨mem_range.mpr small,pos,evenK,mod3,supported⟩
  rw [coefficient_table] at in_table
  have val := prime_coefficient pp in_table eqn
  clear * - eqn val
  omega

#print axioms simple_square_cutoff
end RepeatedSuppliers
