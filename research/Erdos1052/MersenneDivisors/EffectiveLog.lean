import LogarithmicBudget
import ExplicitPrimeDensity

/-! Effective bounds valid for every input satisfying the arithmetic hypotheses. -/
namespace ExponentBudget
open Finset

theorem effective_exponent_moment (E : Finset ℕ) (prime : ∀q∈E,q.Prime) (size : 2≤E.card) :
    (E.card:ℝ)^2*Real.log E.card ≤ 32*↑(∑q∈E,q) :=
  prime_moment_at 0 (fun t _=>PrimeDensity.primeCounting_mul_log_le t) E prime size

theorem effective_log_budget {n:ℕ} (un : Erdos1052.IsUnitaryPerfect n)
    (s : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (five : n.factorization 3=5) :
    ((primes n).card:ℝ)^2 * Real.log (padicValNat 2 n) ≤ 128*(padicValNat 2 n:ℝ) := by
  obtain ⟨h2,h5⟩ := forced_exponents un s five
  have size : 2 ≤ (exponents n).card := Finset.one_lt_card.mpr ⟨2,h2,5,h5,by decide⟩
  rw [card] at size
  have cost := budget un s five
  have pos : 0 < padicValNat 2 n := by
    have two := Finset.single_le_sum (f:=id) (fun (j:ℕ) _ => Nat.zero_le (id j)) h2
    change 2 ≤ ∑q∈exponents n,q at two
    omega
  apply transfer_log pos
  intro _
  exact uniform_log un s five 2 effective_exponent_moment size

#print axioms effective_log_budget
end ExponentBudget
