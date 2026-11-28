import PrimeCoreRange
import PrimeUnitary
import UnitaryCore

/-! The second repeated odd prime is uniformly bounded when the first
repeated odd component is 3². -/
namespace PrimeCore

theorem unitary_prime_range {n q : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (three : n.factorization 3=2) (pr : q.Prime) (big : 3<q)
    (rep : 2≤n.factorization q)
    (simple : ∀p∈n.primeFactors,3<p → p≠q → n.factorization p=1) : 11≤q ∧ q≤397 := by
  apply remaining_prime pr big
  · rintro rfl
    exact CoreTwoFive.unitary_core_impossible unit three rep (fun p m gt => simple _ m (by omega) (by omega))
  · rintro rfl
    exact unitary_seven_empty unit three rep simple
  · by_contra! lo
    exact unitary_large_prime_empty unit three pr lo rep simple

#print axioms unitary_prime_range
end PrimeCore
