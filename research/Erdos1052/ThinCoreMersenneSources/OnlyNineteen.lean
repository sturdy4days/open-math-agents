import ActualNo19
import AllThinH1
import SmallA

/-! The remaining uniform-count problem after excluding the verified no-19 branch. -/
namespace ThinExtensions
open Finset

/-- The unconditional no-19 bound over all admissible cores, including small exponents. -/
theorem no_nineteen_count {n : ℕ} {S : Finset ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (core : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ok : Admissible S) (no : ¬19∣n) :
    (((n.primeFactors.erase 2) \ S).filter (fun p=>p+1=2^(p+1).factorization 2)).card≤2 := by
  have high : padicValNat 2 n≤9 := by
    by_contra! h
    exact no (actual_nineteen up core ok (large_four up core ok h))
  exact small_binary_count up core high

theorem only_nineteen_H1 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2.H1 ↔
    ∃K : ℕ, ∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
      ∀S : Finset ℕ,(∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → Admissible S → 19∣n →
      (((n.primeFactors.erase 2) \ S).filter (fun p=>p+1=2^(p+1).factorization 2)).card≤K := by
  rw [all_thin_H1]
  constructor
  · rintro ⟨K,all⟩
    exact ⟨K,fun n up S core ok _ => all n up S core ok⟩
  · rintro ⟨K,all⟩
    refine ⟨max K 2,?_⟩
    intro n up S core ok
    by_cases present : 19∣n
    · exact (all n up S core ok present).trans (le_max_left ..)
    · exact (no_nineteen_count up core ok present).trans (le_max_right ..)

#print axioms no_nineteen_count
#print axioms only_nineteen_H1
end ThinExtensions
