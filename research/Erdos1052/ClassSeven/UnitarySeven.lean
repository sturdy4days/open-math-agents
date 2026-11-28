import ClassSevenBound

/-! The fixed-core congruence-class finiteness result for the original
FormalConjectures predicate on natural numbers. -/
namespace ClassSeven
open Finset OMA.R_Erdos1052_erdos_1052_R2

def repeatedOddPart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1), p^(n.factorization p)

def simpleSeven (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun p => n.factorization p=1 ∧ p%24=7

/-- The prime-factor sum calculation is the one used in CompletionRank.simple_factors. -/
theorem simple_member {b : ℕ} (b0 : b≠0) {S : Finset ℕ}
    (pr : ∀ q∈S, q.Prime ∧ ¬q∣b) {p : ℕ} (hp : p∈S) :
    (b * ∏ q∈S,q).factorization p = 1 := by
  classical
  have nz : ∀ q∈S, q≠0 := fun q h => (pr _ h).1.ne_zero
  rw [Nat.factorization_mul b0 (prod_ne_zero_iff.mpr nz), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (pr p hp).2, zero_add, Nat.factorization_prod nz,
    Finsupp.finsetSum_apply]
  rw [sum_congr rfl (fun q h => by rw [(pr q h).1.factorization,Finsupp.single_apply])]
  simp [hp]

/-- For fixed repeated odd part c and a fixed cap h on the simple prime
divisors that are 7 modulo 24, only finitely many unitary perfect numbers occur. -/
theorem finite_unitary_perfect (c h : ℕ) :
    {n | Erdos1052.IsUnitaryPerfect n ∧ repeatedOddPart n=c ∧ (simpleSeven n).card≤h}.Finite := by
  classical
  by_cases co : Odd c
  · let eval (z : ℕ × Finset ℕ) := (2^z.1*c) * ∏ p∈z.2,p
    apply ((finite_class_seven_completions co h).image eval).subset
    rintro n ⟨unit,core,nlim⟩
    have split := decompose unit
    dsimp only [repeatedOddPart] at core
    dsimp only at split
    rw [core] at split
    obtain ⟨_,_,S,sub,pr,bal,nEq,_⟩ := split
    let a := n.factorization 2
    let b := 2^a*c
    have b0 : b≠0 := mul_ne_zero (by positivity) co.pos.ne'
    have small : S.filter (fun p => p%24=7) ⊆ simpleSeven n := by
      intro p ph
      obtain ⟨ps,res⟩ := mem_filter.mp ph
      have pn : p ∣ n := by rw [nEq]; exact dvd_mul_of_dvd_right (dvd_prod_of_mem _ ps) _
      have val := simple_member (b:=b) b0 pr ps
      rw [←show n=b*∏q∈S,q from nEq] at val
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(pr p ps).1,pn,unit.2.ne'⟩,val,res⟩
    exact ⟨(a,S), ⟨sub,pr,bal,(card_le_card small).trans nlim⟩,nEq.symm⟩
  · apply Set.finite_empty.subset
    rintro n ⟨unit,core,_⟩
    have dec := decompose unit
    have hn : Odd (repeatedOddPart n) := dec.1
    exact False.elim (co (core ▸ hn))

#print axioms finite_unitary_perfect
end ClassSeven
