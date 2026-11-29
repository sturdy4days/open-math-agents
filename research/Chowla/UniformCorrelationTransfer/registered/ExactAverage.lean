import FormalConjectures.Wikipedia.ChowlaLiouvilleConjecture
import CrossAverage

/-! Specialization to the one-bounded real Liouville sequence. -/
namespace CorrelationTransfer
def liou (n : ℕ) : ℝ := ArithmeticFunction.liouville n

theorem bounded_liou (n : ℕ) : |liou n| ≤ 1 := by
  unfold liou
  by_cases z : n=0
  · simp [z]
  · rw [ArithmeticFunction.liouville_apply z]
    simp

#print axioms bounded_liou
end CorrelationTransfer
