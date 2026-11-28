import FirstRoot48Inputs
import FlexibleGraphScene
import RangeBase

/-! Exclude the indicated induced root in any maximal order-21 counterexample. -/
namespace FirstRoot48
open SimpleGraph BBHExtension
theorem blue (C : SimpleGraph (Fin 21)) (sat : Maximal (fun D : SimpleGraph (Fin 21) => D.CliqueFree 3) C)
    (b : Fin 10 ↪ Fin 21) (root : ∀ i j, C.Adj (b i) (b j) ↔ (decode 10 140868).Adj i j) :
    decode 11 36011161726991698 ⊑ Cᶜ := by
  by_contra no
  obtain ⟨r,h⟩ := FlexibleClauses.scene_of_graph (k:=10) (s:=11) (n:=11) C sat b root no
  exact excluded r h
private theorem same_target : decode 11 36011161726991698 =
    BBHRange.template 11 158495020111019088292975255562 := by
  ext i j
  revert i j
  decide +kernel

theorem registered (C : SimpleGraph (Fin 21)) (sat : Maximal (fun D : SimpleGraph (Fin 21) => D.CliqueFree 3) C)
    (b : Fin 10 ↪ Fin 21) (root : ∀ i j, C.Adj (b i) (b j) ↔ (decode 10 140868).Adj i j) :
    BBHRange.template 11 158495020111019088292975255562 ⊑ Cᶜ := by
  rw [←same_target]
  exact blue C sat b root
end FirstRoot48
#print axioms FirstRoot48.blue
#print axioms FirstRoot48.registered
