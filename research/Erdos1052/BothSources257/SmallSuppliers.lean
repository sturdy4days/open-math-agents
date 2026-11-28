import BothRootActual

/-! Every ordinary prime below the two source cutoffs has a unique larger simple supplier. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

namespace Exponent257
theorem small_prime_supplier {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257)
    (he : n.factorization 257 % 32 = 0) (ha : padicValNat 2 n % 16 = 8)
    (hq : q.Prime) (h2 : 2 < q) (hq257 : q ≠ 257) (hqn : q ∣ n) (hsmall : q < 2071393) :
    ∃! p : ℕ, p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ≠ 257 ∧ n.factorization p = 1 ∧ q ∣ p+1 ∧ 2*q ≤ p+1 := by
  have H : ChaseCase n := ⟨hn,hs,ha⟩
  have hprod : q ∣ 2*n := dvd_mul_of_dvd_right hqn 2
  rw [←prod_eq_two_mul hn] at hprod
  obtain ⟨p,hp,hd⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hprod
  have hp2 : p ≠ 2 := by
    rintro rfl
    rw [Nat.factorization_def n Nat.prime_two,add_comm] at hd
    exact (by omega : ¬2071393 ≤ q) (every_binary_seed_prime hn hs he ha hq hd hq257)
  have hp257 : p ≠ 257 := by
    rintro rfl
    rw [add_comm] at hd
    exact (by omega : ¬3348481 ≤ q) (every_core_seed_prime hn hs he ha hq h2 hq257 hd)
  have pp := Nat.prime_of_mem_primeFactors hp
  have hpmin := pp.two_le
  have ss := H.simple hp (by omega) hp257
  rw [ss,pow_one,add_comm] at hd
  have evenp : 2 ∣ p+1 := by
    have := Nat.odd_iff.mp (pp.odd_iff.mpr (by omega))
    omega
  have cop : Nat.Coprime 2 q := (hq.odd_iff.mpr (by omega)).coprime_two_left
  have hbig := Nat.le_of_dvd (show 0 < p+1 by omega) (cop.mul_dvd_of_dvd_of_dvd evenp hd)
  refine ⟨p,⟨hp,hp2,hp257,ss,hd,hbig⟩,?_⟩
  rintro r ⟨hr,hr2,hr257,_,hdr,_⟩
  have hrmin := (Nat.prime_of_mem_primeFactors hr).two_le
  by_contra hne
  exact H.shared (H.supply hr (by omega) hr257 hdr) (H.supply hp (by omega) hp257 hd) hne hq h2 hq257

#print axioms small_prime_supplier
end Exponent257
