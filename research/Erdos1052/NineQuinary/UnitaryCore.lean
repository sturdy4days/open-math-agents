import ShapeCore
import CostBudget

/-! Apply the registered unitary divisor identities to numbers with odd repeated
core (3^2 5^f), (f≥2). -/
namespace CoreTwoFive

theorem unitary_core_impossible {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (three : n.factorization 3 = 2) (five : 2 ≤ n.factorization 5)
    (ordinary : ∀ p ∈ n.primeFactors, 5 < p → n.factorization p = 1) : False :=
  forbidden_shape unit.2.ne' (UnitaryCost.two_dvd_of_isUnitaryPerfect unit)
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul unit)
    (OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self unit.2.ne')
    three five ordinary

#print axioms unitary_core_impossible

end CoreTwoFive
