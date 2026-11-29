import TruncatedTranslation

/-! Matching the finite translation convention with the registered inclusive sums. -/
namespace CorrelationTransfer
open Finset TruncatedTranslation

noncomputable def average (f g : ℕ → ℝ) (n h : ℕ) : ℝ :=
  (∑ i ∈ range h, |correlation f g n (i+1)|) / ((n:ℝ)*h)

theorem average_nonneg (f g : ℕ → ℝ) (n h : ℕ) : 0 ≤ average f g n h := by
  unfold average
  positivity

theorem from_one (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Icc 1 n, f i = ∑ i ∈ range n, f (i+1) := by
  rw [← Finset.Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

theorem literal (f g : ℕ → ℝ) (n h : ℕ) :
    (∑ i ∈ Icc 1 h, |∑ x ∈ Icc 1 n, f x * g (x+i)| / (n:ℝ)) / (h:ℝ) =
      average f g n h := by
  unfold average correlation
  rw [from_one, ←sum_div, div_div]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [from_one]
  simp only [Nat.add_left_comm, Nat.add_comm]

#print axioms literal
end CorrelationTransfer
