import EmptyCore

namespace CoreTwoFive
open Finset

theorem forbidden_shape {n : ℕ} (nz : n≠0) (even : 2∣n)
    (up : (∏p∈n.primeFactors,(1+p^n.factorization p))=2*n)
    (pp : (∏p∈n.primeFactors,p^n.factorization p)=n)
    (three : n.factorization 3=2) (five : 2≤n.factorization 5)
    (all_simple : ∀p∈n.primeFactors,5<p→n.factorization p=1) : False := by
  let S := n.primeFactors.filter (5 < ·)
  let a := n.factorization 2
  let f := n.factorization 5
  have h2 : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even,nz⟩
  have h3 : 3∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,three]; decide
  have h5 : 5∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega
  have n2 : 2∉S := by simp [S]
  have n3 : 3∉S := by simp [S]
  have n5 : 5∉S := by simp [S]
  have split : n.primeFactors = insert 2 (insert 3 (insert 5 S)) := by
    ext p
    by_cases eq2 : p=2
    · subst p; simp [h2]
    by_cases eq3 : p=3
    · subst p; simp [h3]
    by_cases eq5 : p=5
    · subst p; simp [h5]
    simp only [S,mem_insert,eq2,eq3,eq5,mem_filter,false_or,iff_self_and]
    intro hp
    have pr := Nat.prime_of_mem_primeFactors hp
    by_contra! low
    interval_cases p <;> contradiction
  have dep (p : ℕ) (hp : p∈S) : p^n.factorization p=p := by
    rw [all_simple p (mem_filter.mp hp).1 (mem_filter.mp hp).2,pow_one]
  rw [split,prod_insert (by simp [n2]),prod_insert (by simp [n3]),prod_insert n5,three,
    prod_congr rfl dep] at pp
  rw [split,prod_insert (by simp [n2]),prod_insert (by simp [n3]),prod_insert n5,three,
    prod_congr rfl (fun p hp => congrArg (1+·) (dep p hp))] at up
  apply no_kernel (a:=a) (f:=f) (S:=S) five
  constructor
  · exact fun p m => ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp m).1,(mem_filter.mp m).2⟩
  · have eq := up.trans (congrArg (fun x : ℕ => 2*x) pp.symm)
    change (1+2^a)*((1+3^2)*((1+5^f)*∏p∈S,(1+p))) = 2*(2^a*(3^2*(5^f*(∏p∈S,p)))) at eq
    rw [show (3:ℕ)^2=9 by decide,show (1:ℕ)+9=10 by decide] at eq
    rw [pow_succ]
    simpa only [add_comm,mul_assoc,mul_comm,mul_left_comm] using eq

end CoreTwoFive
