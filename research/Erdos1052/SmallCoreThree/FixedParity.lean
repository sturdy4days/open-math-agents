import UniqueThree

/-! Parity decides the unique supplier of 3 in every completion of a small 3-free powerful core. -/
namespace CompletionRank
open Finset

theorem completion_parity {a c : ℕ} (ha : 0<a) (hc : Odd c)
    (powerful : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (three : ¬ 3 ∣ c) (few : c.primeFactors.card ≤ 5) {S : Finset ℕ}
    (hs : ∀ p ∈ S, Nat.Prime p ∧ ¬ p ∣ 2 ^ a * c)
    (balance : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p) :
    let n := (2^a*c) * ∏ p ∈ S, p
    3 ∈ S ∧
    (Odd a → ¬3 ∣ a ∧ (1+2^a).factorization 3 = 1 ∧
       ∀ p ∈ n.primeFactors, p ≠ 2 → (1+p^n.factorization p).factorization 3 = 0) ∧
    (Even a → ∃ p ∈ c.primeFactors ∪ S, p ≠ 2 ∧ (1+p^n.factorization p).factorization 3 = 1 ∧
       ∀ q ∈ n.primeFactors, q ≠ p → (1+q^n.factorization q).factorization 3 = 0) := by
  classical
  let b := 2^a*c
  let n := b * ∏ p ∈ S, p
  have b0 : b ≠ 0 := mul_ne_zero (pow_ne_zero _ (by decide)) hc.pos.ne'
  have unit : Erdos1052.IsUnitaryPerfect n := completion_unitary b0 hs balance
  have simple := three_mem_of_small_core hc powerful three few hs balance
  have v : n.factorization 3 = 1 := by
    dsimp only [n]
    rw [simple_factors b0 hs,if_pos simple, Nat.factorization_eq_zero_of_not_dvd (hs 3 simple).2,zero_add]
  have hd : 2 ∣ b := dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c
  have mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    hd.trans (dvd_mul_right _ _),unit.2.ne'⟩
  have two_absent : 2 ∉ S := fun h => (hs 2 h).2 hd
  have val : n.factorization 2 = a := by
    dsimp only [n]
    rw [simple_factors b0 hs,if_neg two_absent, add_zero]
    dsimp only [b]
    rw [Nat.factorization_mul (Nat.two_pow_pos a).ne' hc.pos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hc.not_two_dvd_nat, Nat.add_zero]
  have par := supplier_parity unit v mem
  dsimp only at par
  rw [val] at par
  refine ⟨simple,par.1,?_⟩
  intro even
  obtain ⟨p,pm,p2,prec,others⟩ := par.2 even
  refine ⟨p,?_,p2,prec,others⟩
  have pp := Nat.prime_of_mem_primeFactors pm
  have d := Nat.dvd_of_mem_primeFactors pm
  change p ∣ (2^a*c) * ∏ q ∈ S, q at d
  rcases pp.dvd_mul.mp d with core | tail
  · rcases pp.dvd_mul.mp core with seed | cdiv
    · have eq : 2=p := (Nat.prime_two.dvd_iff_eq pp.ne_one).mp (pp.dvd_of_dvd_pow seed)
      exact (p2 eq.symm).elim
    · exact mem_union_left S (Nat.mem_primeFactors.mpr ⟨pp,cdiv,hc.pos.ne'⟩)
  · obtain ⟨q,qm,dq⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp tail
    have eq : q=p := ((hs q qm).1.dvd_iff_eq pp.ne_one).mp dq
    exact mem_union_right _ (eq ▸ qm)

#print axioms completion_parity
end CompletionRank
