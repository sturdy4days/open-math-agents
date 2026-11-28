import FeeTable
import Mathlib.Data.Nat.Prime.Defs

namespace UnitChain
def alternatives (s p r : ℕ) : Prop :=
  2000000≤(p-1)*amt s r ∨ (p+1)*(1000000+amt s p)≤p*(1000000+amt s r)
instance (s p r : ℕ) : Decidable (alternatives s p r) := by unfold alternatives; infer_instance

def rowOK (s r : ℕ) : Prop := ∀j : Fin ((2000000/(amt s r)+3)/(2*r)+1),
  let p := 2*r*j.val-1
  alternatives s p r ∨ ¬Allowed s p ∨ ¬p.Prime
instance (s r : ℕ) : Decidable (rowOK s r) := by unfold rowOK; infer_instance

end UnitChain
