import GrowingWindows

/-! How the iterated-scale averaged statement supplies one good fixed window. -/
namespace GrowingWindows
open Filter
open scoped Topology

theorem sparse_of_iterated (A : ℕ → ℕ → ℝ)
    (weak : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ n in atTop, A n k < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧ 1 / (k:ℝ) < ε ∧ ∀ᶠ n in atTop, A n k < ε := by
  intro ε pos
  obtain ⟨k₀, big⟩ := exists_nat_gt (1 / ε)
  obtain ⟨k₁, good⟩ := eventually_atTop.1 (weak ε pos)
  let k := max (k₀ + 1) k₁
  have h₀ : k₀ < k := (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  have kp : 0 < k := by omega
  have kr : 0 < (k : ℝ) := by exact_mod_cast kp
  have bound : 1 / ε < (k:ℝ) := big.trans (by exact_mod_cast h₀)
  refine ⟨k,kp,(div_lt_iff₀ kr).2 ?_,good k (le_max_right ..)⟩
  simpa [mul_comm] using (div_lt_iff₀ pos).1 bound

#print axioms sparse_of_iterated
end GrowingWindows
