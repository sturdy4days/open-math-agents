import RankFive
import SixSupportCard
import CoverFive

/-! At least six distinct squared odd prime divisors are required in a unitary-perfect number coprime to 3. -/
namespace SixRank.Sieve

theorem six_repeated_odd {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n) (three : ¬3∣n) :
    6 ≤ (ThreeRank.Sieve.repeatedOdd n).card := by
  have lower := ThreeRank.Sieve.five_repeated_odd unit three
  have ne := initial_excludes unit three coverfive
  change (ThreeRank.Sieve.repeatedOdd n).card ≠ 5 at ne
  omega

#print axioms six_repeated_odd
end SixRank.Sieve
