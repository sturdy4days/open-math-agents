import LocalFamilyCutoff
import LocalTwelveCertificate
import LocalTwentyTwoCertificate
import ElevenAnchorCutoff

/-! Three almost-cliques of order ten that force the 41-edge target. -/

namespace AnchorFamily
open SimpleGraph LocalEleven

/-- The missing graph is a three-edge star and a disjoint edge. -/
abbrev StarPair := BBHRange.template 10 8244
/-- The missing tree has a degree-three vertex with arm lengths one, two and two. -/
abbrev ThreeArms := BBHRange.template 10 17179881506

private theorem star_test : ∀ i j : Fin 10, i<j →
    (StarPair.Adj i j ↔ (1106 : Nat).testBit (RamseyClauses.edge i.val j.val)=false) := by decide +kernel

private theorem arms_test : ∀ i j : Fin 10, i<j →
    (ThreeArms.Adj i j ↔ (1557 : Nat).testBit (RamseyClauses.edge i.val j.val)=false) := by decide +kernel

theorem from_star (C : SimpleGraph (Fin 21)) (free : C.CliqueFree 3) (anchor : StarPair ⊑ Cᶜ) :
    Target ⊑ Cᶜ := by
  exact LocalFamily.from_anchor 1106 StarPair star_test LocalTwelve.impossible C free anchor

theorem from_arms (C : SimpleGraph (Fin 21)) (free : C.CliqueFree 3) (anchor : ThreeArms ⊑ Cᶜ) :
    Target ⊑ Cᶜ := by
  exact LocalFamily.from_anchor 1557 ThreeArms arms_test LocalTwentyTwo.impossible C free anchor

theorem cert_iff_three : BBHRange.Cert 11 9444734656926049394710 ↔
    ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 → (¬Anchor ⊑ Cᶜ) → (¬StarPair ⊑ Cᶜ) →
      (¬ThreeArms ⊑ Cᶜ) → Target ⊑ Cᶜ := by
  constructor
  · intro cert C tri _ _ _
    exact BBHFinite.covers _ _ cert C tri
  · intro solve
    apply cert_iff_avoiding.2
    intro C tri noCycle
    by_cases star : StarPair ⊑ Cᶜ
    · exact from_star C tri star
    by_cases tree : ThreeArms ⊑ Cᶜ
    · exact from_arms C tri tree
    exact solve C tri noCycle star tree
end AnchorFamily
#print axioms AnchorFamily.from_star
#print axioms AnchorFamily.from_arms
#print axioms AnchorFamily.cert_iff_three
