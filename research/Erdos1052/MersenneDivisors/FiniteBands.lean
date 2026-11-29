import CandidateBudget
import SmallExponentTable

/-! A quantitative bound for the first interval of the registered binary
exponent sieve, by explicit proper divisors of excluded Mersenne numbers. -/
namespace ExponentBudget
open Finset

theorem bound_107 {n : ℕ} (un : Erdos1052.IsUnitaryPerfect n)
    (s : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (five : n.factorization 3=5) :
    107*(primes n).card ≤ padicValNat 2 n+823 := by
  have bound := admissible_cutoff un s five 107 SmallExponentTable.small
    (fun _ low _ pm=>SmallExponentTable.below_107 low pm)
  have penalty : (∑e∈SmallExponentTable.small,(107-e))=823 := by decide
  rwa [penalty] at bound

theorem ten_when_below_354 {n : ℕ} (un : Erdos1052.IsUnitaryPerfect n)
    (s : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (five : n.factorization 3=5)
    (cap : padicValNat 2 n<354) : (primes n).card≤10 := by
  have h := bound_107 un s five
  omega

#print axioms ten_when_below_354
end ExponentBudget
