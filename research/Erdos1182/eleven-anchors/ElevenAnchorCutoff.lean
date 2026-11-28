import LocalElevenCertificate
import LocalElevenModel
import LocalElevenExtend

/-!
# An almost-clique of order ten forces the second 41-edge order-eleven template

The anchor is the complement in K10 of the disjoint union of a 5-cycle and an edge.
The local theorem requires one red exterior edge. In a host of order 21, the other
case gives an eleven-vertex independent set outside the anchor.
-/

namespace LocalEleven
open SimpleGraph

/-- A red edge outside the prescribed blue anchor suffices in an arbitrary host. -/
theorem from_pair {V : Type*} (C : SimpleGraph V) (free : C.CliqueFree 3) (b : Anchor.Copy Cᶜ)
    {x y : V} (ox : x∉Set.range b) (oy : y∉Set.range b) (red : C.Adj x y) : Target ⊑ Cᶜ := by
  obtain ⟨p,fix,px,py⟩ := extendPair b.toEmbedding ox oy red.ne
  by_contra no
  obtain ⟨a,h⟩ := facts C free p (fun i j adj => by rw [fix i,fix j]; exact (b.toHom.map_adj adj).2)
    (by simpa [px,py] using red) no
  exact impossible h

/-- Every red-triangle-free coloring of K21 with the blue anchor contains the blue target. -/
theorem from_anchor (C : SimpleGraph (Fin 21)) (free : C.CliqueFree 3) (anchor : Anchor ⊑ Cᶜ) :
    Target ⊑ Cᶜ := by
  classical
  obtain ⟨b⟩ := anchor
  by_cases edge : ∃ x∉Set.range b, ∃ y∉Set.range b, C.Adj x y
  · obtain ⟨x,ox,y,oy,red⟩ := edge
    exact from_pair C free b ox oy red
  · let S := Set.range b
    let U := (Sᶜ : Set (Fin 21))
    have sizeS : Fintype.card S = 10 :=
      (Fintype.card_congr (Equiv.ofInjective b b.injective)).symm.trans (Fintype.card_fin _)
    have sizeU : Fintype.card U = 11 := by
      rw [show Fintype.card U=Fintype.card (Fin 21)-Fintype.card S from Fintype.card_subtype_compl _,
          Fintype.card_fin,sizeS]
    let e : Fin 11 ≃ U := Fintype.equivOfCardEq (by simpa using sizeU.symm)
    let p : Fin 11 ↪ Fin 21 := e.toEmbedding.trans (Function.Embedding.subtype U)
    refine ⟨⟨⟨p,?_⟩,p.injective⟩⟩
    intro i j h
    exact ⟨p.injective.ne h.ne,fun adj => edge ⟨_,(e i).2,_,(e j).2,adj⟩⟩

/-- Only triangle-free hosts that also avoid the blue K10 minus C5 and K2 remain. -/
theorem cert_iff_avoiding : BBHRange.Cert 11 9444734656926049394710 ↔
    ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 → (¬ Anchor ⊑ Cᶜ) → Target ⊑ Cᶜ := by
  constructor
  · intro cert C ht _
    exact BBHFinite.covers _ _ cert C ht
  · intro restricted
    apply BBHFinite.certificate_of_universal (by decide)
    intro C free
    by_cases anchor : Anchor ⊑ Cᶜ
    · exact from_anchor C free anchor
    · exact restricted C free anchor
end LocalEleven
#print axioms LocalEleven.from_pair
#print axioms LocalEleven.from_anchor
#print axioms LocalEleven.cert_iff_avoiding
