import PrimeCoreExclusion
import CostBudget

/-! Reduction of genuine unitary-perfect numbers to the square-core balance. -/
namespace PrimeCore
open Finset

theorem unitary_kernel {n q : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (three : n.factorization 3 = 2) (qp : q.Prime) (big : 5 < q)
    (repeated : 2 ≤ n.factorization q)
    (simple : ∀ p ∈ n.primeFactors, 3 < p → p ≠ q → n.factorization p = 1) :
    ∃ S, Kernel (n.factorization 2) q (n.factorization q) S := by
  have nz := unit.2.ne'
  have up := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul unit
  have pp := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self nz
  have h2 : 2∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,UnitaryCost.two_dvd_of_isUnitaryPerfect unit,nz⟩
  have h3 : 3∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,three]; decide
  have hq : q∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega
  have five : 5∣2*n := by
    rw [←up]
    apply Dvd.dvd.trans _ (dvd_prod_of_mem (fun i => 1+i^n.factorization i) h3)
    rw [three]; decide
  have d5 : 5∣n := ((show Nat.Prime 5 by decide).dvd_mul.mp five).resolve_left (by decide)
  have h5 : 5∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,d5,nz⟩
  have efive := simple 5 h5 (by decide) (by omega)
  let S := n.primeFactors.filter (fun p => 5<p ∧ p≠q)
  have n2 : 2∉S := by simp [S]
  have n3 : 3∉S := by simp [S]
  have n5 : 5∉S := by simp [S]
  have nq : q∉S := by simp [S]
  have split : n.primeFactors = insert 2 (insert 3 (insert 5 (insert q S))) := by
    ext p
    by_cases e2 : p=2
    · subst p; simp [h2]
    by_cases e3 : p=3
    · subst p; simp [h3]
    by_cases e5 : p=5
    · subst p; simp [h5]
    by_cases eq : p=q
    · subst p; simp [hq]
    simp only [S,mem_insert,e2,e3,e5,eq,mem_filter,false_or,ne_eq,not_false_eq_true,
      and_true,iff_self_and]
    intro hp
    have rp := Nat.prime_of_mem_primeFactors hp
    by_contra! low
    interval_cases p <;> contradiction
  have dep (p : ℕ) (m : p∈S) : p^n.factorization p=p := by
    obtain ⟨pf,lo,ne⟩ := mem_filter.mp m
    rw [simple p pf (by omega) ne,pow_one]
  have q2 : 2≠q := by omega
  have q3 : 3≠q := by omega
  have q5 : 5≠q := by omega
  rw [split,prod_insert (by simp [n2,q2]),prod_insert (by simp [n3,q3]),
    prod_insert (by simp [n5,q5]),prod_insert nq,three,efive,prod_congr rfl dep] at pp
  rw [split,prod_insert (by simp [n2,q2]),prod_insert (by simp [n3,q3]),
    prod_insert (by simp [n5,q5]),prod_insert nq,three,efive,
    prod_congr rfl (fun p hp => congrArg (1+·) (dep p hp))] at up
  refine ⟨S,qp,big,fun p m => ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp m).1,
    (mem_filter.mp m).2⟩,?_⟩
  have eq := up.trans (congrArg (2*·) pp.symm)
  simp only [pow_one,show (3:ℕ)^2=9 by decide,show 1+(9:ℕ)=10 by decide,
    show 1+(5:ℕ)=6 by decide, Nat.add_comm 1] at eq
  nlinarith only [eq]

theorem unitary_large_prime_empty {n q : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (three : n.factorization 3 = 2) (qp : q.Prime) (big : 401 ≤ q)
    (repeated : 2 ≤ n.factorization q)
    (simple : ∀ p ∈ n.primeFactors, 3 < p → p ≠ q → n.factorization p = 1) : False := by
  obtain ⟨S,h⟩ := unitary_kernel unit three qp (by omega) repeated simple
  exact large_prime_empty big repeated h

theorem unitary_seven_empty {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (three : n.factorization 3 = 2) (repeated : 2 ≤ n.factorization 7)
    (simple : ∀ p ∈ n.primeFactors, 3 < p → p ≠ 7 → n.factorization p = 1) : False := by
  obtain ⟨S,h⟩ := unitary_kernel unit three (by decide) (by decide) repeated simple
  exact seven_empty repeated h

#print axioms unitary_kernel
#print axioms unitary_large_prime_empty
#print axioms unitary_seven_empty
#print axioms SquareCore.mixed_grid_401
#print axioms SquareCore.seven_full_grid
end PrimeCore
