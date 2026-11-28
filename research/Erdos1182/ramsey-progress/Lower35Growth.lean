import Lower35Value
import TenGrowth

/-! Propagating the 35-edge eleven-vertex example through the triangle attachment. -/

namespace Lower35
theorem growth (n : ℕ) (hn : 10 ≤ n) : (3*n+1)/2 + 18 ≤ Erdos1182.f n := by
  by_cases ten : n=10
  · subst n
    exact BBHTriangle.ten_and_above 10 (by decide)
  · have larger : 11 ≤ n := by omega
    have inherited := BBHTriangle.growth (n:=11) (by decide) (n-11)
    rw [show 11+(n-11)=n by omega] at inherited
    have base := density
    omega
end Lower35
#print axioms Lower35.growth
