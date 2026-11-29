import Mathlib

/-! Uniform averages from arbitrarily good fixed windows and a finite block estimate. -/
namespace GrowingWindows
open Filter
open scoped Topology

/-- A sparse supply of fixed good windows suffices. The threshold for the ambient
length may depend on that single chosen window. -/
theorem tendsto_cross_uniform (A B : ℕ → ℕ → ℝ)
    (nonneg : ∀ n h, 0 ≤ A n h)
    (good : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧ 1 / (k:ℝ) < ε ∧
      ∀ᶠ n in atTop, B n k < ε)
    (bound : ∀ n h k : ℕ, 0 < k → k ≤ h → k ≤ n →
      A n h ^ 2 ≤ 8 * (1 / (k:ℝ) + 2 * B n k + 2 * (k:ℝ) / (n:ℝ)))
    (H : ℕ → ℕ) (grows : Tendsto H atTop atTop) :
    Tendsto (fun n => A n (H n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε pos
  let δ := ε^2/41
  have dp : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨k, kp, recip, small⟩ := good δ dp
  obtain ⟨n₀, n₀large⟩ := exists_nat_gt ((k:ℝ)/δ)
  filter_upwards [small, (tendsto_atTop.1 grows k), eventually_ge_atTop k, eventually_ge_atTop (n₀+1)] with n fixed hk hn nn
  have npos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have nl : (n₀:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show n₀ ≤ n by omega)
  have ratio : (k:ℝ) / n < δ := (div_lt_iff₀ npos).2 (by
    have tmp := (div_lt_iff₀ dp).1 (n₀large.trans_le nl)
    linarith)
  have est := bound n (H n) k kp hk hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (nonneg n (H n))]
  have sq : A n (H n)^2 < ε^2 := by
    calc
      A n (H n)^2 ≤ _ := est
      _ < 40 * δ := by linarith [show 2*(k:ℝ)/(n:ℝ) = 2*((k:ℝ)/n) by ring]
      _ < ε^2 := by dsimp [δ]; nlinarith [sq_pos_of_pos pos]
  nlinarith [nonneg n (H n)]

#print axioms tendsto_cross_uniform
end GrowingWindows
