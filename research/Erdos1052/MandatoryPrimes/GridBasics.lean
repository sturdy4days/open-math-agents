import Mathlib.Data.Rat.Cast.Order

namespace SevenForce

def gain (p : ℕ) : ℚ := ((p : ℚ) + 1) / p
def gridValue (x : ℕ × ℕ) := 2^(x.1 + 1) * 3^x.2

end SevenForce
