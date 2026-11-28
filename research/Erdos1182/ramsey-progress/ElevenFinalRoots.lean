import ElevenResidual
import ExactRootCutoff

/-! After the induced seven-cycle case, 158 indexed root geometries remain. -/
namespace ElevenResidual
open SimpleGraph BBHExtension ElevenRoots LocalEleven

def remaining (t : Fin 158) : Fin 176 := residual ((61 : Fin 159).succAbove t)

private theorem exactRoot : representative (residual 61) = 1181268 := by decide +kernel

/-- A complete, unconditional 158-case reduction of the registered order-eleven host certificate. -/
theorem cert_iff_158 : BBHRange.Cert 11 9444734656926049394710 ↔
    ∀ t : Fin 158, ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
      (∃ b : Fin 10 ↪ Fin 21, ∀ i j, C.Adj (b i) (b j) ↔ (decode 10 (representative (remaining t))).Adj i j) →
      Target ⊑ Cᶜ := by
  constructor
  · intro certificate t C tri _
    exact BBHFinite.covers _ _ certificate C tri
  · intro tests
    apply cert_iff_159.2
    intro t C tri anchor
    by_cases special : t=61
    · subst t
      rw [exactRoot] at anchor
      exact ExactRoot.from_anchor C tri anchor
    · obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq special
      subst t
      exact tests k C tri anchor
end ElevenResidual
#print axioms ElevenResidual.cert_iff_158
