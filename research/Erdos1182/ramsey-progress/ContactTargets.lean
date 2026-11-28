import ContactForcing

/-! Four explicit placements of the same six-edge tree in the missing edges of the registered order-twelve targets. -/
namespace ContactTargets
open SimpleGraph ContactTree

def masks : Fin 4 → Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302]
def placement : Fin 4 → Fin 12 → Fin 12 := ![![0,1,2,4,6,7,5,8,9,10,11,3],![1,0,3,5,9,10,4,6,7,8,11,2],![1,3,2,4,5,7,6,8,9,10,11,0],![0,4,2,3,5,6,7,8,9,10,11,1]]

private theorem inj : ∀ t : Fin 4, Function.Injective (placement t) := by
  unfold Function.Injective
  decide +kernel

private theorem maps_edges : ∀ (t : Fin 4) (i j : Fin 12), BlueTreeᶜ.Adj i j →
    (BBHRange.template 12 (masks t))ᶜ.Adj (placement t i) (placement t j) := by decide +kernel

theorem tree_in_target (t : Fin 4) : BlueTreeᶜ ⊑ (BBHRange.template 12 (masks t))ᶜ :=
  ⟨⟨⟨placement t, fun {i j} => maps_edges t i j⟩,inj t⟩⟩

theorem registered (t : Fin 4) (C : SimpleGraph (Fin 23)) (tri : C.CliqueFree 3)
    (anchor : Anchor ⊑ Cᶜ) : BBHRange.template 12 (masks t) ⊑ Cᶜ :=
  target_from_anchor _ (tree_in_target t) C tri anchor

/-- For each registered target, it remains to consider hosts that avoid the blue K₁₁ minus one edge. -/
theorem cert_iff_avoiding (t : Fin 4) : BBHRange.Cert 12 (masks t) ↔
    ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 → (¬ Anchor ⊑ Cᶜ) → BBHRange.template 12 (masks t) ⊑ Cᶜ := by
  constructor
  · intro cert C tri _
    exact BBHFinite.covers _ _ cert C tri
  · intro restricted
    apply BBHFinite.certificate_of_universal (by decide)
    intro C tri
    by_cases h : Anchor ⊑ Cᶜ
    · exact registered t C tri h
    · exact restricted C tri h

theorem first (C : SimpleGraph (Fin 23)) (tri : C.CliqueFree 3) (anchor : Anchor ⊑ Cᶜ) :
    BBHRange.template 12 14855280693082744087392632874 ⊑ Cᶜ := registered 0 C tri anchor

theorem second (C : SimpleGraph (Fin 23)) (tri : C.CliqueFree 3) (anchor : Anchor ⊑ Cᶜ) :
    BBHRange.template 12 4951760378943817067685560330 ⊑ Cᶜ := registered 1 C tri anchor

theorem third (C : SimpleGraph (Fin 23)) (tri : C.CliqueFree 3) (anchor : Anchor ⊑ Cᶜ) :
    BBHRange.template 12 604831853708092460023990 ⊑ Cᶜ := registered 2 C tri anchor

theorem fourth (C : SimpleGraph (Fin 23)) (tri : C.CliqueFree 3) (anchor : Anchor ⊑ Cᶜ) :
    BBHRange.template 12 40564825856395375891792278241302 ⊑ Cᶜ := registered 3 C tri anchor

end ContactTargets
#print axioms ContactTargets.tree_in_target
#print axioms ContactTargets.registered
#print axioms ContactTargets.cert_iff_avoiding
#print axioms ContactTargets.first
#print axioms ContactTargets.second
#print axioms ContactTargets.third
#print axioms ContactTargets.fourth
