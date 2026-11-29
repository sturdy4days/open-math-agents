import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1
import MovingCore

/-! Recover the unitary-perfect integer and its two odd prime supports from a
witness to the fixed powerful-core test in reduction 6792. -/
namespace FixedComposite
open Finset
open OMA.R_Erdos1052_erdos_1052_R2_H2_R1

def sigma (n : ℕ) := ∏ p ∈ n.primeFactors, (1+p^n.factorization p)
def completion (a c : ℕ) (S : Finset ℕ) := (2^a*c)*(∏p∈S,p)

theorem recover {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (powerful : ∀p∈c.primeFactors,2≤c.factorization p)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*c)
    (bal : sigma (2^a*c)*(∏p∈S,(1+p)) = (2*(2^a*c))*(∏p∈S,p)) :
    let n := completion a c S
    Erdos1052.IsUnitaryPerfect n ∧ padicValNat 2 n=a ∧
    (∀p,p∈c.primeFactors ↔ p.Prime ∧ p≠2 ∧ p^2∣n) ∧
    UnaryPartition.simple n c.primeFactors=S := by
  classical
  let b:=2^a*c
  let m:=∏p∈S,p
  let n:=b*m
  change Erdos1052.IsUnitaryPerfect n ∧ padicValNat 2 n=a ∧ _ ∧ _
  have cn : c≠0 := fun h=>by simp [h] at hc
  have bn : b≠0 := mul_ne_zero (pow_ne_zero _ (by decide)) cn
  have mn : m≠0 := prod_ne_zero_iff.mpr (fun p hp=>(pr p hp).1.ne_zero)
  have nn : n≠0 := mul_ne_zero bn mn
  have p2b : 2∣b := (dvd_pow_self 2 ha.ne').trans (dvd_mul_right ..)
  have ns2 : 2∉S := fun h=>(pr 2 h).2 p2b
  have nc2 : ¬2∣c := by exact_mod_cast hc.not_two_dvd_nat
  have nd (q : ℕ) (qm:q∈S) : q∉b.primeFactors := fun h=>(pr q qm).2 (Nat.dvd_of_mem_primeFactors h)
  have dj : Disjoint b.primeFactors S := disjoint_left.mpr (fun q qb qs=>nd q qs qb)
  have factors : n.primeFactors=b.primeFactors ∪ S := by
    change (b*m).primeFactors=_
    rw [Nat.primeFactors_mul bn mn,Nat.primeFactors_prod (fun p h=>(pr p h).1)]
  have v (q : ℕ) : n.factorization q = b.factorization q+(if q∈S then 1 else 0) := by
    change (b*m).factorization q=_
    rw [Nat.factorization_mul bn mn,Finsupp.add_apply,OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1.factorization_prime_prod (fun p h=>(pr p h).1)]
  have vb (q : ℕ) : b.factorization q = (if 2=q then a else 0)+c.factorization q := by
    change (2^a*c).factorization q=_
    rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) cn,Finsupp.add_apply,Nat.prime_two.factorization_pow,Finsupp.single_apply]
  have vb_old (q : ℕ) (qb:q∈b.primeFactors) : n.factorization q=b.factorization q := by
    have h : q∉S := fun qs=>nd q qs qb
    simp [v,h]
  have vnew (q : ℕ) (qs:q∈S) : n.factorization q=1 := by
    have h : b.factorization q=0 := Nat.factorization_eq_zero_of_not_dvd (pr q qs).2
    simp [v,qs,h]
  have sU : sigma n = sigma b * ∏p∈S,(1+p) := by
    unfold sigma
    rw [factors,prod_union dj]
    have left : (∏p∈b.primeFactors,(1+p^n.factorization p))=∏p∈b.primeFactors,(1+p^b.factorization p) :=
      prod_congr rfl fun p hp=>by rw [vb_old p hp]
    have right : (∏p∈S,(1+p^n.factorization p))=∏p∈S,(1+p) := prod_congr rfl fun p hp=>by rw [vnew p hp,pow_one]
    rw [left,right]
  have nbal : sigma n=2*n := by rw [sU,bal]; dsimp [n]; ring
  have unitary : Erdos1052.IsUnitaryPerfect n := by
    refine ⟨?_,Nat.pos_of_ne_zero nn⟩
    have eq := Graham1052.sum_udiv_eq_prod nn
    rw [Graham1052.sum_udiv_eq_sum_proper_add nn] at eq
    change _=sigma n at eq
    omega
  have core (q : ℕ) : q∈c.primeFactors ↔ q.Prime ∧ q≠2 ∧ q^2∣n := by
    constructor
    · intro qm
      have pp:=Nat.prime_of_mem_primeFactors qm
      have qd:=Nat.dvd_of_mem_primeFactors qm
      have neq : q≠2 := fun h=>nc2 (h ▸ qd)
      refine ⟨pp,neq,(pp.pow_dvd_iff_le_factorization nn).mpr ?_⟩
      rw [v,vb]
      have := powerful q qm
      omega
    · rintro ⟨pp,neq,sq⟩
      by_contra absent
      have val : c.factorization q=0 := Nat.factorization_eq_zero_of_not_dvd (fun dv=>absent (Nat.mem_primeFactors.mpr ⟨pp,dv,cn⟩))
      have ge := (pp.pow_dvd_iff_le_factorization nn).mp sq
      rw [v,vb,if_neg (Ne.symm neq),val] at ge
      split at ge <;> omega
  refine ⟨unitary,?_,core,?_⟩
  · rw [←Nat.factorization_def n Nat.prime_two,v,vb]
    simp [ns2,Nat.factorization_eq_zero_of_not_dvd nc2]
  · change (n.primeFactors.erase 2) \ c.primeFactors=S
    ext q
    constructor
    · intro h
      obtain ⟨hm,hc0⟩:=mem_sdiff.mp h
      obtain ⟨nq,qm⟩:=mem_erase.mp hm
      rw [factors] at qm
      obtain qb|qs:=mem_union.mp qm
      · have pp:=Nat.prime_of_mem_primeFactors qb
        have divides:=Nat.dvd_of_mem_primeFactors qb
        obtain two|cd:=pp.dvd_mul.mp divides
        · have eq: q=2 := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow two)
          exact False.elim (nq eq)
        · exact False.elim (hc0 (Nat.mem_primeFactors.mpr ⟨pp,cd,cn⟩))
      · exact qs
    · intro qs
      have nq : q≠2 := fun eq=>ns2 (eq ▸ qs)
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨nq,?_⟩,?_⟩
      · rw [factors]
        exact mem_union_right _ qs
      · intro cm
        exact (pr q qs).2 ((Nat.dvd_of_mem_primeFactors cm).trans (dvd_mul_left ..))

#print axioms recover
end FixedComposite
