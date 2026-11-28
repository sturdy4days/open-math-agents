import SharpenCore
import FastCut0
import FastCut1
import FastCut2
import FastCut3
import FastCut4
import FastCut5
import FastCut6
import FastCut7
import FastCut8
import FastCut9
import FastCut10
import FastCut11
import FastCut12
import FastCut13
import FastCut14
import FastCut15

/-! The sixteen finite product bounds give the asserted valuation and divisibility conclusions. -/
namespace UnitaryCost

theorem four_prime_certificate (s : Scenario) :
    (43/40:ℚ)*(∏ p ∈ Finset.range 20000, donorBonus s p)*charge^(limit s) < 2 := by
  rcases s with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d
  · exact Cut0.certificate
  · exact Cut8.certificate
  · exact Cut4.certificate
  · exact Cut12.certificate
  · exact Cut2.certificate
  · exact Cut10.certificate
  · exact Cut6.certificate
  · exact Cut14.certificate
  · exact Cut1.certificate
  · exact Cut9.certificate
  · exact Cut5.certificate
  · exact Cut13.certificate
  · exact Cut3.certificate
  · exact Cut11.certificate
  · exact Cut7.certificate
  · exact Cut15.certificate

theorem two_exponent_1440 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n) :
    1440 ≤ n.factorization 2 := lower_1440_of_certificate four_prime_certificate h h3

theorem two_power_divides {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n) :
    2^1440 ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization h.2.ne').mpr (two_exponent_1440 h h3)

theorem branch_1444 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n)
    (cong : n.factorization 2 % 8 = 4) : 1444 ≤ n.factorization 2 := by
  have := two_exponent_1440 h h3
  omega

theorem sharp_certificate (s : Scenario) :
    sharpSeed*(∏ p ∈ Finset.range 20000, donorBonus s p)*charge^(limit s)<2 := by
  rcases s with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d
  · exact sharpen_scenario Cut0.scenario Cut0.w (fun j hj => Cut0.verified ⟨j,hj⟩) (by decide +kernel) (by decide +kernel)
  · exact sharpen_scenario Cut8.scenario Cut8.w (fun j hj => Cut8.verified ⟨j,hj⟩) (by decide +kernel) (by decide +kernel)
  · exact sharpen_scenario Cut4.scenario Cut4.w (fun j hj => Cut4.verified ⟨j,hj⟩) (by decide +kernel) (by decide +kernel)
  · exact sharpen_scenario Cut12.scenario Cut12.w (fun j hj => Cut12.verified ⟨j,hj⟩) (by decide +kernel) (by decide +kernel)
  · exact sharpen_scenario Cut2.scenario Cut2.w (fun j hj => Cut2.verified ⟨j,hj⟩) (by decide +kernel) (by decide +kernel)
  · exact sharpen_scenario Cut10.scenario Cut10.w (fun j hj => Cut10.verified ⟨j,hj⟩) (by decide +kernel) (by decide +kernel)
  · exact sharpen_scenario Cut6.scenario Cut6.w (fun j hj => Cut6.verified ⟨j,hj⟩) (by decide +kernel) (by decide +kernel)
  · exact sharpen_scenario Cut14.scenario Cut14.w (fun j hj => Cut14.verified ⟨j,hj⟩) (by decide +kernel) (by decide +kernel)
  · exact sharpen_scenario Cut1.scenario Cut1.w (fun j hj => Cut1.verified ⟨j,hj⟩) (by decide +kernel) (by decide +kernel)
  · exact sharpen_scenario Cut9.scenario Cut9.w (fun j hj => Cut9.verified ⟨j,hj⟩) (by decide +kernel) (by decide +kernel)
  · exact sharpen_scenario Cut5.scenario Cut5.w (fun j hj => Cut5.verified ⟨j,hj⟩) (by decide +kernel) (by decide +kernel)
  · exact sharpen_scenario Cut13.scenario Cut13.w (fun j hj => Cut13.verified ⟨j,hj⟩) (by decide +kernel) (by decide +kernel)
  · exact sharpen_scenario Cut3.scenario Cut3.w (fun j hj => Cut3.verified ⟨j,hj⟩) (by decide +kernel) (by decide +kernel)
  · exact sharpen_scenario Cut11.scenario Cut11.w (fun j hj => Cut11.verified ⟨j,hj⟩) (by decide +kernel) (by decide +kernel)
  · exact sharpen_scenario Cut7.scenario Cut7.w (fun j hj => Cut7.verified ⟨j,hj⟩) (by decide +kernel) (by decide +kernel)
  · exact sharpen_scenario Cut15.scenario Cut15.w (fun j hj => Cut15.verified ⟨j,hj⟩) (by decide +kernel) (by decide +kernel)

theorem two_exponent_1480 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n) :
    1480 ≤ n.factorization 2 := by
  have := two_exponent_1440 h h3
  exact lower_1480_of_certificate sharp_certificate h h3 (by omega)

theorem sharp_two_power_divides {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n) :
    2^1480 ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization h.2.ne').mpr (two_exponent_1480 h h3)

theorem branch_1484 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n)
    (cong : n.factorization 2 % 8 = 4) : 1484 ≤ n.factorization 2 := by
  have := two_exponent_1480 h h3
  omega

end UnitaryCost

#print axioms UnitaryCost.simple_donor_budget
#print axioms UnitaryCost.exponent_even_of_mod_three
#print axioms UnitaryCost.donor_local
#print axioms UnitaryCost.FixedProduct.le_run
#print axioms UnitaryCost.primeRows_certified
#print axioms UnitaryCost.four_prime_certificate
#print axioms UnitaryCost.two_exponent_1440
#print axioms UnitaryCost.two_power_divides
#print axioms UnitaryCost.branch_1444
#print axioms UnitaryCost.two_exponent_1480
#print axioms UnitaryCost.sharp_two_power_divides
#print axioms UnitaryCost.branch_1484
