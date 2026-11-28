import OddCount
import WeightedSize
import FourPrimeResult
import RankCut0
import RankCut1
import RankCut2
import RankCut3
import RankCut4
import RankCut5
import RankCut6
import RankCut7
import RankCut8
import RankCut9
import RankCut10
import RankCut11
import RankCut12
import RankCut13
import RankCut14
import RankCut15

/-! A simultaneous bound for the exponent of two, the number of odd components, and the number itself. -/
namespace UnitaryCost

theorem rank_certificate (s : Scenario) :
    (1000001/1000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus s p)*base2^1039*charge^(limit s) < 2 := by
  rcases s with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d
  · exact RankCut0.certificate
  · exact RankCut8.certificate
  · exact RankCut4.certificate
  · exact RankCut12.certificate
  · exact RankCut2.certificate
  · exact RankCut10.certificate
  · exact RankCut6.certificate
  · exact RankCut14.certificate
  · exact RankCut1.certificate
  · exact RankCut9.certificate
  · exact RankCut5.certificate
  · exact RankCut13.certificate
  · exact RankCut3.certificate
  · exact RankCut11.certificate
  · exact RankCut7.certificate
  · exact RankCut15.certificate

theorem odd_prime_count {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n) :
    1040 ≤ (n.primeFactors.erase 2).card := by
  have ha := two_exponent_1480 h h3
  exact rank_lower_of_certificate rank_certificate h h3 (by omega)

theorem size_4353 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n) :
    10^4353 < n := WeightedSize.size_from_bounds h h3 (two_exponent_1480 h h3) (odd_prime_count h h3)

theorem frey_bounds {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n) :
    2^1480 ∣ n ∧ 1040 ≤ (n.primeFactors.erase 2).card ∧ 10^4353 < n :=
  ⟨sharp_two_power_divides h h3,odd_prime_count h h3,size_4353 h h3⟩

end UnitaryCost

#print axioms UnitaryCost.rankJoin
#print axioms UnitaryCost.rank_lower_of_certificate
#print axioms UnitaryCost.WeightedSize.smallest_product
#print axioms UnitaryCost.rank_certificate
#print axioms UnitaryCost.odd_prime_count
#print axioms UnitaryCost.size_4353
#print axioms UnitaryCost.frey_bounds
