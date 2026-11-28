import ChainRules
import SmoothSupportAll
import SmoothGridBound

/-! A 3-free unitary perfect number must have a repeated odd prime outside 5, 17 and 29. -/
namespace ThreeFree17
open Finset

theorem repeated_prime_outside {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n) :
    ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ∧ p∉({5,17,29}:Finset ℕ) := by
  by_contra! no
  apply no_supported_unitary_all hn h3 _ full_leaf_bound
  exact fun p hp hp2 hd => no p hp hp2 hd

theorem four_repeated_of_exponent17 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h17 : 17∈S)
    (e : n.factorization 17 % 4 = 2) : 4 ≤ S.card := by
  by_contra! small
  have eq := support_eq hn h3 hS (by omega) h17 e
  obtain ⟨p,hp,hp2,hd,out⟩ := repeated_prime_outside hn h3
  exact out (show p∈threeSupport by rw [eq]; exact (hS p).mpr ⟨hp,hp2,hd⟩)

#print axioms repeated_prime_outside
#print axioms four_repeated_of_exponent17
end ThreeFree17
