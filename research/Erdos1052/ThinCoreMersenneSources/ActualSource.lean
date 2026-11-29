import NonlinearSource

/-! Unique suppliers in the sparse repeated-prime family of PR 42328. -/

namespace ThickSource
open Finset

theorem mersenne_residue {q : ℕ} (qp : q.Prime) (h : q+1=2^((q+1).factorization 2)) :
    q%4=3 := by
  let k := (q+1).factorization 2
  change q+1 = 2^k at h
  have lo := qp.two_le
  have hk : 2 ≤ k := by
    by_contra! lt
    interval_cases k <;> simp_all
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hk
  rw [hb,pow_add] at h
  change q+1=4*2^b at h
  omega

theorem one_factor {n q : ℕ} (unit : Erdos1052.IsUnitaryPerfect n) (qm:q∈n.primeFactors)
    (qt : q≠2) (simple : ¬q^2∣n) :
    ∃! p : ℕ, p∈n.primeFactors ∧ q∣p^n.factorization p+1 := by
  let f := fun p : ℕ => p^n.factorization p+1
  have bal : ∏p∈n.primeFactors,f p=2*n := by
    simpa [f,Nat.add_comm] using (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul unit)
  have qp := Nat.prime_of_mem_primeFactors qm
  have prodDiv : q∣∏p∈n.primeFactors,f p := bal ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors qm) 2
  obtain ⟨p,pm,pd⟩ := (qp.prime.dvd_finsetProd_iff _).mp prodDiv
  refine ⟨p,⟨pm,pd⟩,?_⟩
  rintro r ⟨rm,rd⟩
  by_contra ne
  have d : f p ∣ ∏t∈n.primeFactors.erase r,f t := dvd_prod_of_mem _ (mem_erase.mpr ⟨Ne.symm ne,pm⟩)
  apply simple
  have cop := ((Nat.coprime_primes qp Nat.prime_two).mpr qt).pow_left 2
  apply cop.dvd_of_dvd_mul_left
  rw [←bal,← mul_prod_erase _ f rm,pow_two]
  exact mul_dvd_mul rd (pd.trans d)

/-- Every simple Mersenne divisor has a single source. Repeated sources are positive
modulo three and have odd exponent. Nonlinear divisibility costs a common odd prime. -/
theorem actual_source {n q : ℕ} {S : Finset ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (core : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (big : ∀p∈S,128≤p) (four : 4∣padicValNat 2 n)
    (ev : ∀p∈S,p%3=2 → Even (n.factorization p))
    (qm : q ∈ ((n.primeFactors.erase 2) \ S))
    (pure : q+1=2^((q+1).factorization 2)) :
    ∃ p∈n.primeFactors, q∣p^n.factorization p+1 ∧
      (∀ r∈n.primeFactors,q∣r^n.factorization r+1 → r=p) ∧
      p≠2 ∧ Odd (n.factorization p) ∧
      ((p∉S ∧ q∣p+1 ∧ q<p) ∨ (p∈S ∧ p%3=1 ∧
        (q∣p+1 ∨ ∃ ℓ : ℕ, ℓ.Prime ∧ Odd ℓ ∧ ℓ∣n.factorization p ∧ ℓ∣(q-1)/2))) := by
  obtain ⟨h,qns⟩ := mem_sdiff.mp qm
  obtain ⟨q2,qn⟩ := mem_erase.mp h
  have qp := Nat.prime_of_mem_primeFactors qn
  have sq : ¬q^2∣n := fun h => qns ((core q).mpr ⟨qp,q2,h⟩)
  obtain ⟨p,⟨pn,dv⟩,uniq⟩ := one_factor unit qn q2 sq
  have res := mersenne_residue qp pure
  have odd := exponent_odd qp res dv
  have p2 : p≠2 := by
    rintro rfl
    rw [Nat.factorization_def n Nat.prime_two] at odd
    obtain ⟨k,hk⟩ := four
    obtain ⟨j,hj⟩ := odd
    omega
  refine ⟨p,pn,dv,(fun r rm h=>uniq r ⟨rm,h⟩),p2,odd,?_⟩
  have pp := Nat.prime_of_mem_primeFactors pn
  by_cases ps : p∈S
  · right
    have p3 : p%3≠0 := by
      intro z
      have d := Nat.dvd_of_mod_eq_zero z
      have eqn := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp d
      have hh := big p ps
      omega
    have pneg : p%3≠2 := fun z=> (Nat.not_even_iff_odd.mpr odd) (ev p ps z)
    exact ⟨ps,by omega,linear_or_common_prime qp res dv⟩
  · left
    have t := pp.factorization_pos_of_dvd unit.2.ne' (Nat.dvd_of_mem_primeFactors pn)
    have b : ¬2≤n.factorization p := fun h=>ps ((core p).mpr ⟨pp,p2,(pp.pow_dvd_iff_le_factorization unit.2.ne').mpr h⟩)
    have ep : n.factorization p=1 := by omega
    rw [ep,pow_one] at dv
    refine ⟨ps,dv,?_⟩
    have le := Nat.le_of_dvd (by omega : 0<p+1) dv
    have noeq : q≠p := by
      rintro rfl
      have := Nat.dvd_sub dv (dvd_refl q)
      exact qp.not_dvd_one (by simpa using this)
    have qodd := qp.odd_of_ne_two q2
    have podd := pp.odd_of_ne_two p2
    obtain ⟨i,hi⟩ := qodd
    obtain ⟨j,hj⟩ := podd
    omega

#print axioms actual_source
end ThickSource
