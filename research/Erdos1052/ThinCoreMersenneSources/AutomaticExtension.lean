import ActualFiveChain

/-! The apparent extension hypothesis of #42328 H1 follows from its arithmetic
core using the five-chain theorem of @adammcarter (historical #1159). -/
namespace ThinExtensions
open Finset

theorem unitary_padic_pos {n : ℕ} (up : Erdos1052.IsUnitaryPerfect n) : 0<padicValNat 2 n := by
  by_contra! bound
  have zero := Nat.eq_zero_of_le_zero bound
  have bal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul up
  have self := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self up.2.ne'
  have odd : 2∉n.primeFactors := by
    intro mem
    have pos := Nat.prime_two.factorization_pos_of_dvd up.2.ne' (Nat.dvd_of_mem_primeFactors mem)
    rw [Nat.factorization_def n Nat.prime_two,zero] at pos
    omega
  have filt : (n.primeFactors.filter (fun p=>p≠2))=n.primeFactors :=
    filter_eq_self.mpr (fun p mem eq=>odd (eq ▸ mem))
  have upper := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le up
  rw [filt,zero] at upper
  by_cases empty : n.primeFactors.card=0
  · rw [card_eq_zero.mp empty,prod_empty] at bal
    omega
  obtain ⟨p,single⟩ := Finset.card_eq_one.mp (show n.primeFactors.card=1 by omega)
  rw [single,prod_singleton] at bal self
  have eq : n=1 := by omega
  simp [eq] at single

theorem nonfive_even {n z : ℕ} {S : Finset ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (core : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ok : Admissible S)
    (five : 5∣n) (pr : z.Prime) (ne : z≠5) (res : z%3=2) : Even (n.factorization z) := by
  by_contra odd
  have od := Nat.not_even_iff_odd.mp odd
  have div : z∣n := by
    by_contra dn
    rw [Nat.factorization_eq_zero_of_not_dvd dn] at odd
    exact odd (by decide)
  have zm := Nat.mem_primeFactors.mpr ⟨pr,div,up.2.ne'⟩
  have fm := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5),five,up.2.ne'⟩
  have fone := small_prime_simple up core ok fm (by decide) (by decide)
  have th := simple_child_mem up fm fone Nat.prime_three (by decide) (by decide)
  have sq : ¬3^2∣n := fun d=>by
    have big := (ok.1 3 ((core 3).mpr ⟨by decide,by decide,d⟩)).2.1
    omega
  obtain ⟨w,_,unique⟩ := ThickSource.one_factor up th (by decide) sq
  have factor : z+1∣z^n.factorization z+1 := by
    simpa only [one_pow] using (od.nat_add_dvd_pow_add_pow z 1)
  have zw := unique z ⟨zm,(show 3∣z+1 by omega).trans factor⟩
  have fw := unique 5 ⟨fm,by rw [fone,pow_one];decide⟩
  exact ne (zw.trans fw.symm)

/-- Unitary perfection and an admissible repeated core at 4|v₂(n) imply every
extension clause of the target. This implication does not assume 3|n or a
negative-class seed in advance. -/
theorem automatic_extension {n : ℕ} {S : Finset ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (core : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ok : Admissible S)
    (four : 4∣padicValNat 2 n) :
    ∀N : Finset ℕ,S⊆N → Admissible N →
      (∃z∈N,z∣2^(padicValNat 2 n)+1 ∧ z%3=2) ∧
      ∀z∈N,z%3=2 → Even (n.factorization z) := by
  have pos := unitary_padic_pos up
  have sixteen := thin_core_sixteen up core ok four
  obtain ⟨five,_,_⟩ := actual_five_chain up core ok (by omega)
  obtain ⟨k,shape⟩ := four
  have mod3 : (2^(padicValNat 2 n)+1)%3=2 := by
    rw [shape,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  obtain ⟨p,pp,sd,neg⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 _ mod3
  have p2 : p≠2 := by
    intro eq
    have od : Odd (2^(padicValNat 2 n)+1) := (Even.pow_of_ne_zero (by decide : Even (2:ℕ)) pos.ne').add_one
    exact (Nat.not_even_iff_odd.mpr od) (even_iff_two_dvd.mpr (eq ▸ sd))
  have p5 : p≠5 := by
    intro eq
    apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1.not_dvd_fourth_5 (2^k)
    simpa only [shape,Nat.mul_comm 4 k,pow_mul,eq] using sd
  have pm := seed_prime_mem up pos pp p2 sd
  have inS : p∈S := by
    by_contra no
    have po : n.factorization p=1 := by
      have positive := pp.factorization_pos_of_dvd up.2.ne' (Nat.dvd_of_mem_primeFactors pm)
      have hi : ¬2≤n.factorization p := fun h=>no ((core p).mpr ⟨pp,p2,
        (pp.pow_dvd_iff_le_factorization up.2.ne').mpr h⟩)
      omega
    exact p5 (negative_donor_is_five up core ok five pm neg po)
  intro N sub adm
  refine ⟨⟨p,sub inS,sd,neg⟩,?_⟩
  intro z zm zneg
  have ⟨pr,large,_⟩ := adm.1 z zm
  exact nonfive_even up core ok five pr (by omega) zneg

#print axioms unitary_padic_pos
#print axioms nonfive_even
#print axioms automatic_extension
end ThinExtensions
