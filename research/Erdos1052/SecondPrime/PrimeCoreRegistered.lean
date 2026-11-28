import PrimeCoreExclusion
import Mathlib.Algebra.BigOperators.Associated

namespace PrimeCore
open Finset

def exponents (c : ℕ) : Set ℕ :=
  {a : ℕ | let b := 2^a*c
           let u := ∏r∈b.primeFactors,(1+r^b.factorization r)
           5≤a ∧ ∃ S : Finset ℕ,4≤S.card ∧ S⊆Icc 3 u ∧
            (∀ p∈S,p.Prime ∧ ¬p∣b) ∧ u*(∏p∈S,(1+p))=(2*b)*∏p∈S,p}

theorem fixed_components {a q f : ℕ} (pr : q.Prime) (big : 5<q) (ha : 0<a) (hf : 0<f) :
    (∏r∈(2^a*(9*q^f)).primeFactors,(1+r^(2^a*(9*q^f)).factorization r)) =
      (2^a+1)*10*(q^f+1) := by
  let b := 2^a*(9*q^f)
  have qp := pr.pos
  have v (l : ℕ) : b.factorization l =
      (if 2=l then a else 0) + (if 3=l then 2 else 0) + (if q=l then f else 0) := by
    change (2^a*(3^2*q^f)).factorization l=_
    rw [Nat.factorization_mul (by positivity) (by positivity),Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_pow,Nat.factorization_pow,Nat.factorization_pow,
      Nat.prime_two.factorization,Nat.prime_three.factorization,pr.factorization]
    simp only [Finsupp.add_apply,Finsupp.smul_single,Finsupp.single_apply,smul_eq_mul,mul_one]
    split_ifs <;> omega
  have m : b.primeFactors = {2,3,q} := by
    ext l
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,v]
    simp only [mem_insert,mem_singleton]
    split_ifs <;> omega
  change (∏r∈b.primeFactors,(1+r^b.factorization r))=_
  rw [m]
  have nq2 : q≠2 := by omega
  have nq3 : q≠3 := by omega
  simp [v,nq2,nq2.symm,nq3,nq3.symm,add_comm,mul_assoc]

theorem kernel_of_registered {a q f : ℕ} (pr : q.Prime) (big : 5<q) (hf : 2≤f)
    (mem : a∈exponents (9*q^f)) : ∃ S : Finset ℕ,Kernel a q f S := by
  obtain ⟨ha,M,_,_,ordinary,eq⟩ := mem
  rw [fixed_components pr big (by omega) (by omega)] at eq
  have pr5 : Nat.Prime 5 := by decide
  have no5 : ¬5∣q := fun dv => (show (5:ℕ)≠q by omega) ((Nat.prime_dvd_prime_iff_eq pr5 pr).mp dv)
  have no2 : ¬5∣(2:ℕ) := by decide
  have not5base : ¬5∣2*(2^a*(9*q^f)) := by
    intro dvd
    have t := (pr5.dvd_mul.mp dvd).resolve_left no2
    have u := (pr5.dvd_mul.mp t).resolve_left (fun d => no2 (pr5.dvd_of_dvd_pow d))
    have v := (pr5.dvd_mul.mp u).resolve_left (by decide : ¬5∣9)
    exact no5 (pr5.dvd_of_dvd_pow v)
  have dv : 5∣(2*(2^a*(9*q^f)))*(∏p∈M,p) := by
    rw [←eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 5∣10) _) _) _
  have dm := (pr5.dvd_mul.mp dv).resolve_left not5base
  obtain ⟨r,mr,dr⟩ := (pr5.prime.dvd_finsetProd_iff _).mp dm
  have er : 5=r := (Nat.prime_dvd_prime_iff_eq pr5 (ordinary r mr).1).mp dr
  have m5 : 5∈M := er ▸ mr
  refine ⟨M.erase 5, pr,big,?_,?_⟩
  · intro p mp
    obtain ⟨ne5,mp'⟩ := mem_erase.mp mp
    obtain ⟨prime,forbid⟩ := ordinary p mp'
    have s2 : 2 ∣ 2^a*(9*q^f) := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    have s3 : 3 ∣ 2^a*(9*q^f) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide : 3∣9) _) _
    have sq : q ∣ 2^a*(9*q^f) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _) _
    refine ⟨prime,?_,fun eq => forbid (eq ▸ sq)⟩
    by_contra! low
    interval_cases p <;> contradiction
  · rw [←mul_prod_erase M (fun p=>1+p) m5,←mul_prod_erase M (fun p=>p) m5] at eq
    simp only [Nat.reduceAdd,add_comm 1] at eq
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<30)
    calc
      _ = (2^a+1)*10*(q^f+1)*(6*∏p∈M.erase 5,(p+1)) := by ring
      _ = (2*(2^a*(9*q^f)))*(5*∏p∈M.erase 5,p) := eq
      _ = _ := by ring

theorem registered_large_prime_empty {q f : ℕ} (pr : q.Prime) (big : 401≤q) (hf : 2≤f) :
    exponents (9*q^f)=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a m
  obtain ⟨_,h⟩ := kernel_of_registered pr (by omega) hf m
  exact large_prime_empty big hf h

theorem registered_seven_empty {f : ℕ} (hf : 2≤f) : exponents (9*7^f)=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a m
  obtain ⟨_,h⟩ := kernel_of_registered (by decide : Nat.Prime 7) (by decide) hf m
  exact seven_empty hf h

end PrimeCore
