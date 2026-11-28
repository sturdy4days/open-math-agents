import LocalExceptional
import FixedBound

/-! A fixed odd core admits only finitely many registered completions with
a bounded count of simple support primes congruent to 7 modulo 24. -/
namespace ClassSeven
open Finset

theorem bounded_class_seven_exponents {c : ℕ} (hc : Odd c) (h : ℕ) :
    ∃ M : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      (∀ p∈S, p.Prime ∧ ¬p∣2^a*c) → FixedTail.Balanced a c S →
      (S.filter (fun p => p%24=7)).card ≤ h → a ≤ M := by
  obtain ⟨M,bound⟩ := bounded_exponents_of_exception_cap hc (exceptionBudget c h)
  refine ⟨M,fun a S pr bal seven => ?_⟩
  by_cases ha : 0<a
  · exact bound a S pr bal (local_exceptional ha hc bal pr seven)
  · omega

/-- The size of each squarefree prime support is allowed to vary. -/
theorem finite_class_seven_completions {c : ℕ} (hc : Odd c) (h : ℕ) :
    {z : ℕ × Finset ℕ | z.2 ⊆ Icc 3 (FixedCore.sigma (2^z.1*c)) ∧
      (∀p∈z.2,p.Prime ∧ ¬p∣2^z.1*c) ∧ FixedTail.Balanced z.1 c z.2 ∧
      (z.2.filter (fun p => p%24=7)).card ≤ h}.Finite := by
  classical
  obtain ⟨M,bound⟩ := bounded_class_seven_exponents hc h
  let pool := (range (M+1)).biUnion fun a =>
    ({a}:Finset ℕ) ×ˢ (Icc 3 (FixedCore.sigma (2^a*c))).powerset
  apply pool.finite_toSet.subset
  rintro ⟨a,S⟩ ⟨sub,pr,bal,seven⟩
  apply mem_biUnion.mpr
  refine ⟨a, mem_range.mpr (by have := bound a S pr bal seven; omega),?_⟩
  exact mem_product.mpr ⟨mem_singleton_self _,mem_powerset.mpr sub⟩

/-- In particular, the minimum fork child in the live H2 is bounded on the
subfamily satisfying any given class-seven cap. -/
theorem bounded_fork_with_class_cap {c : ℕ} (hc : Odd c) (h : ℕ) :
    ∃ B : ℕ, ∀ a S, S ⊆ Icc 3 (FixedCore.sigma (2^a*c)) →
      (∀p∈S,p.Prime ∧ ¬p∣2^a*c) → FixedTail.Balanced a c S →
      (S.filter (fun p => p%24=7)).card ≤ h → ∀ p∈S, ∀ r : ℕ, min p r ≤ B := by
  obtain ⟨M,bound⟩ := bounded_class_seven_exponents hc h
  let B := (range (M+1)).sup (fun a => FixedCore.sigma (2^a*c))
  refine ⟨B,fun a S sub pr bal seven p hp r => ?_⟩
  have ma : a∈range (M+1) := mem_range.mpr (by have := bound a S pr bal seven; omega)
  exact ((min_le_left p r).trans (mem_Icc.mp (sub hp)).2).trans
    (le_sup (f:=fun a => FixedCore.sigma (2^a*c)) ma)

#print axioms bounded_class_seven_exponents
#print axioms finite_class_seven_completions
#print axioms bounded_fork_with_class_cap
end ClassSeven
