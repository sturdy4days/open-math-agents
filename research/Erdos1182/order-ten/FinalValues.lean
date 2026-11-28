import FiniteClassification
import SharpThreshold
import TerminalArithmetic

/-! Exact edge and degree extrema for order ten, and the sharp Ramsey threshold of the witness. -/

namespace FiniteTen
open SimpleGraph BBHExtension
theorem certificate : BBHRange.Cert 10 72057645653176374 :=
  Terminal18.exact_certificate classification
theorem values : Erdos1182.F 10 = 18 ∧ Erdos1182.f 10 = 33 :=
  Terminal18.ten_values classification
theorem exact_order (k : ℕ) :
    (∀ H : SimpleGraph (Fin k), H.CliqueFree 3 → decode 10 Terminal18.target ⊑ Hᶜ) ↔ 19 ≤ k :=
  Terminal18.sharp_threshold classification k
end FiniteTen
#print axioms FiniteTen.certificate
#print axioms FiniteTen.values
#print axioms FiniteTen.exact_order
