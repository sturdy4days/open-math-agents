import BinaryRootBound
import Five257Bridge

/-! A uniform lower bound for every non-257 prime divisor of the binary seed. -/

namespace Exponent257

theorem every_binary_seed_prime {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257)
    (he : n.factorization 257 % 32 = 0) (ha : padicValNat 2 n % 16 = 8)
    (hq : q.Prime) (hd : q ∣ 2^(padicValNat 2 n)+1) (h257 : q ≠ 257) :
    2071393 ≤ q := by
  have H : ChaseCase n := ⟨hn,hs,ha⟩
  have hmin := (actual_lower H he).1
  exact binary_seed_bound_of_five H he (ExpoFive257.five_of_large H he (by omega)) hq hd h257

#print axioms every_binary_seed_prime
end Exponent257
