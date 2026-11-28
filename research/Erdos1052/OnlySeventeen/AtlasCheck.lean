import AtlasProduct
import KernelRatio

namespace PrimeAtlas
open CoreTwoFive

def highBad (q : ℕ) : ℚ := if q%3=1 ∨ q=11 then 1055/1000 else 1122/1000
def eightBad (q : ℕ) : ℚ := if q=257 then 1122/1000 else 1055/1000

def Checks (q : ℕ) : Prop :=
  factor 2 5 * factor q 2 * (gridCap q*1) ≤ 3/2 ∧
  factor 2 8 * factor q 2 * (gridCap q*eightBad q) ≤ 3/2 ∧
  factor 2 12 * factor q 2 * (gridCap q*highBad q) ≤ 3/2

end PrimeAtlas
