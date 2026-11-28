import KernelLarge
import KernelSmall

namespace CoreTwoFive
open Finset

/-- No squarefree ordinary tail can solve the unitary product equation with
odd repeated components 3² and 5^f, at any binary exponent. -/
theorem no_kernel {a f : ℕ} {S : Finset ℕ} (hf : 2≤f) : ¬Kernel a f S := by
  intro h
  rcases le_or_gt a 8 with small|big
  · exact small_kernel_impossible h hf small
  · exact large_kernel_impossible h hf big

theorem fixed_components (a f : ℕ) (ha : 0<a) (hf : 0<f) :
    (∏ q∈(2^a*(9*5^f)).primeFactors, (1+q^(2^a*(9*5^f)).factorization q)) =
      (2^a+1)*10*(5^f+1) := by
  let b := 2^a*(9*5^f)
  have pr5 : Nat.Prime 5 := by decide
  have v (q : ℕ) : b.factorization q =
      (if 2=q then a else 0) + (if 3=q then 2 else 0) + (if 5=q then f else 0) := by
    change (2^a*(3^2*5^f)).factorization q = _
    rw [Nat.factorization_mul (by positivity) (by positivity),Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_pow,Nat.factorization_pow,Nat.factorization_pow,
      Nat.prime_two.factorization,Nat.prime_three.factorization,pr5.factorization]
    simp only [Finsupp.add_apply,Finsupp.smul_single,Finsupp.single_apply,smul_eq_mul,mul_one]
    split_ifs <;> omega
  have m : b.primeFactors = {2,3,5} := by
    ext q
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,v]
    simp only [mem_insert,mem_singleton]
    split_ifs <;> omega
  change (∏q∈b.primeFactors,(1+q^b.factorization q))=_
  rw [m]
  simp [v,add_comm,mul_assoc]

/-- Exactly the exponent set in the registered two-prime-core question at
c = 9·5^f. It is empty for every f at least two. -/
theorem registered_core_empty (f : ℕ) (hf : 2≤f) :
    {a : ℕ | let b := 2^a*(9*5^f)
             let u := ∏ q∈b.primeFactors,(1+q^b.factorization q)
             5≤a ∧ ∃ S : Finset ℕ, 4≤S.card ∧ S⊆Icc 3 u ∧
                (∀ p∈S,p.Prime ∧ ¬p∣b) ∧
                u*(∏p∈S,(1+p))=(2*b)*∏p∈S,p} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a data
  obtain ⟨ha,S,_,_,ordinary,eq⟩ := data
  apply no_kernel (a:=a) (S:=S) hf
  constructor
  · intro p hp
    obtain ⟨pr,no⟩ := ordinary p hp
    refine ⟨pr,?_⟩
    have s2 : 2 ∣ 2^a*(9*5^f) := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    have s3 : 3 ∣ 2^a*(9*5^f) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide : 3∣9) _) _
    have s5 : 5 ∣ 2^a*(9*5^f) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _) _
    by_contra! low
    interval_cases p <;> contradiction
  · rw [fixed_components a f (by omega) (by omega)] at eq
    simpa only [add_comm 1,pow_succ,mul_assoc,mul_comm,mul_left_comm] using eq

theorem registered_slice_finite (f : ℕ) (hf : 2≤f) :
    {a : ℕ | let b := 2^a*(9*5^f)
             let u := ∏ q∈b.primeFactors,(1+q^b.factorization q)
             5≤a ∧ ∃ S : Finset ℕ, 4≤S.card ∧ S⊆Icc 3 u ∧
                (∀ p∈S,p.Prime ∧ ¬p∣b) ∧
                u*(∏p∈S,(1+p))=(2*b)*∏p∈S,p}.Finite := by
  rw [registered_core_empty f hf]
  exact Set.finite_empty

end CoreTwoFive
