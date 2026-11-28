import RankFour
import CoverFour

/-! At least five distinct odd primes occur to exponent two or more. -/
namespace ThreeRank.Sieve

theorem five_repeated_odd {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n) (three : ¬3∣n) :
    5 ≤ (repeatedOdd n).card := by
  have lower := four_repeated_odd unit three
  have remaining := initial_excludes unit three coverfour
  omega

#print axioms five_repeated_odd
end ThreeRank.Sieve
