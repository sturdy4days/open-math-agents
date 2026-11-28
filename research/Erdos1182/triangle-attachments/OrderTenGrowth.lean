import TriangleAttachment
import FinalValues

/-! An explicit uniform lower bound from the exact order-ten triangle-good witness. -/

namespace BBHTriangle
open Erdos1182

theorem ten_and_above (n : ℕ) (h : 10 ≤ n) : 3*n/2 + 18 ≤ f n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have b := growth (n:=10) (by decide) k
  rw [FiniteTen.values.2] at b
  omega

end BBHTriangle
#print axioms BBHTriangle.ten_and_above
