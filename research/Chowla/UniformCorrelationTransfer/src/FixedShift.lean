import CrossTransfer
import SparseGood

/-! Positive fixed-shift autocorrelation limits suffice for all growing windows
of cross-correlations with an arbitrary bounded, length-dependent partner. -/
namespace CorrelationTransfer
open Filter Finset TruncatedTranslation
open scoped Topology

theorem fixed_window_of_fixed_shifts (f : ℕ → ℝ)
    (fixed : ∀ h : ℕ, 0 < h → Tendsto (fun n : ℕ => correlation f f n h / (n:ℝ)) atTop (𝓝 0))
    (k : ℕ) : Tendsto (fun n => average f f n k) atTop (𝓝 0) := by
  have single (h : ℕ) : Tendsto (fun n : ℕ => |correlation f f n (h+1) / (n:ℝ)|) atTop (𝓝 0) := by
    simpa using (fixed (h+1) (by omega)).abs
  have full := tendsto_finsetSum (range k) (fun h _ => single h)
  have result := full.div_const (k:ℝ)
  simpa [average, abs_div, ← sum_div, div_div] using result

theorem good_of_fixed_shifts (f : ℕ → ℝ)
    (fixed : ∀ h : ℕ, 0 < h → Tendsto (fun n : ℕ => correlation f f n h / (n:ℝ)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧ 1 / (k:ℝ) < ε ∧ ∀ᶠ n in atTop, average f f n k < ε := by
  apply GrowingWindows.sparse_of_iterated
  intro ε pos
  exact .of_forall (fun k => (fixed_window_of_fixed_shifts f fixed k).eventually_lt_const pos)

theorem cross_uniform_of_fixed_shifts (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (hg : ∀ n x, |g n x| ≤ 1)
    (fixed : ∀ h : ℕ, 0 < h → Tendsto (fun n : ℕ => correlation f f n h / (n:ℝ)) atTop (𝓝 0))
    (H : ℕ → ℕ) (grows : Tendsto H atTop atTop) :
    Tendsto (fun n => average f (g n) n (H n)) atTop (𝓝 0) :=
  cross_uniform f g hf hg (good_of_fixed_shifts f fixed) H grows

#print axioms good_of_fixed_shifts
#print axioms cross_uniform_of_fixed_shifts
end CorrelationTransfer
