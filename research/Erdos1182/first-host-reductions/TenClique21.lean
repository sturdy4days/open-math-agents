import BipartiteLower
import MatchingOrder
import Mathlib.Tactic.FinCases

/-! A blue ten-clique forces the first registered 41-edge target at order twenty-one. -/
namespace FirstBipartite
namespace TenClique
open Finset SimpleGraph
variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
private abbrev Role := Fin 2 ⊕ (Fin 5 ⊕ Fin 4)
private def role : V → Role :=
  ![.inr (.inr 0),.inl 0,.inr (.inr 1),.inl 1,.inr (.inr 2),.inr (.inl 3),
    .inr (.inl 2),.inr (.inr 3),.inr (.inl 4),.inr (.inl 1),.inr (.inl 0)]
private def ok : Role → Role → Bool
  | .inl _, .inr (.inr _) | .inr (.inr _), .inl _ => false
  | _, _ => true

omit [DecidableRel G.Adj] in
/-- Two nonadjacent exterior vertices with five common blue neighbors in a blue ten-set. -/
theorem shared_blue (S A : Finset α) (nS : S.card=10) (Ain : A ⊆ S) (nA : A.card=5)
    (free : ∀ a ∈ S, ∀ b ∈ S, ¬G.Adj a b)
    (y z : α) (oy : y∉S) (oz : z∉S) (ne : y ≠ z) (off : ¬G.Adj y z)
    (aj : ∀ a ∈ A, ¬ G.Adj y a ∧ ¬ G.Adj z a) : Target ⊑ Gᶜ := by
  classical
  let _ := LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  let B := S \ A
  have nB : B.card = 5 := by simp [B,card_sdiff_of_subset Ain,nS,nA]
  let fB (i : Fin 4) := B.orderEmbOfFin nB (i.castLE (by decide))
  let fA := A.orderEmbOfFin nA
  let inside : (Fin 5 ⊕ Fin 4) → α := Sum.elim fA fB
  have memA (i : Fin 5) : inside (.inl i) ∈ A := orderEmbOfFin_mem A nA i
  have memB (i : Fin 4) : inside (.inr i) ∈ B := orderEmbOfFin_mem B nB _
  have memS (i) : inside i ∈ S := by
    rcases i with i|i
    · exact Ain (memA i)
    · exact (mem_sdiff.mp (memB i)).1
  have iinj : Function.Injective inside := by
    rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (fA.injective h)
    · exact False.elim ((mem_sdiff.mp (memB b)).2 (h ▸ memA a))
    · exact False.elim ((mem_sdiff.mp (memB a)).2 (h.symm ▸ memA b))
    · exact congrArg Sum.inr (Fin.ext (congrArg (fun x : Fin 5 => x.val) ((B.orderEmbOfFin nB).injective h)))
  let out : Fin 2 → α := ![y,z]
  have outside (i : Fin 2) : out i ∉ S := by fin_cases i <;> assumption
  have oinj : Function.Injective out := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact (ne h).elim | exact (ne h.symm).elim
  let loc : Role → α := Sum.elim out inside
  have linj : Function.Injective loc := by
    rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (oinj h)
    · change out a = inside b at h
      exact False.elim (outside a (h.symm ▸ memS b))
    · change inside a = out b at h
      exact False.elim (outside b (h ▸ memS a))
    · exact congrArg Sum.inr (iinj h)
  have r (i j : Role) (allowed : ok i j = true) : ¬G.Adj (loc i) (loc j) := by
    rcases i with i|i <;> rcases j with j|j
    · fin_cases i <;> fin_cases j <;> first | exact G.loopless.irrefl _ | exact off | exact fun h => off h.symm
    · rcases j with j|j
      · fin_cases i <;> first | exact (aj _ (memA j)).1 | exact (aj _ (memA j)).2
      · contradiction
    · rcases i with i|i
      · fin_cases j <;> first | exact fun h => (aj _ (memA i)).1 h.symm | exact fun h => (aj _ (memA i)).2 h.symm
      · contradiction
    · exact free _ (memS i) _ (memS j)
  have ri : Function.Injective role := by decide +kernel
  have rules : ∀ i j, Target.Adj i j → ok (role i) (role j) = true := by decide +kernel
  let f : Target →g Gᶜ := { toFun := loc ∘ role, map_rel' := fun {i j} h =>
    ⟨(linj.comp ri).ne h.ne, r _ _ (rules i j h)⟩ }
  exact ⟨f.toCopy (linj.comp ri)⟩

theorem forced (n : Fintype.card α = 21) (tri : G.CliqueFree 3) (S : Finset α) (nS : S.card=10)
    (free : ∀ a ∈ S, ∀ b ∈ S, ¬G.Adj a b) : Target ⊑ Gᶜ := by
  classical
  by_contra no
  let T := Sᶜ
  have nT : T.card = 11 := by simp [T,card_compl,n,nS]
  let C (v : α) := S ∩ G.neighborFinset v
  have sub (v) : C v ⊆ S := inter_subset_left
  have enough (v) (hv : v ∈ T) : 5 ≤ (C v).card := edges_to_clique G S nS free no v (mem_compl.mp hv)
  have dis {x y : α} (adj : G.Adj x y) : Disjoint (C x) (C y) := by
    refine disjoint_left.mpr ?_
    intro v hx hy
    have xv := (G.mem_neighborFinset x v).mp (mem_inter.mp hx).2
    have yv := (G.mem_neighborFinset y v).mp (mem_inter.mp hy).2
    exact G.isIndepSet_neighborSet_of_triangleFree tri v xv.symm yv.symm adj.ne adj
  by_cases path : ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, y ≠ z ∧ G.Adj x y ∧ G.Adj x z
  · obtain ⟨x,hx,y,hy,z,hz,yz,xy,xz⟩ := path
    have a := complementary_contacts (sub x) (sub y) (dis xy) (k:=5) nS (enough x hx) (enough y hy)
    apply no (shared_blue G S (C x) nS (sub x) a.1 free y z (mem_compl.mp hy) (mem_compl.mp hz) yz
      (G.isIndepSet_neighborSet_of_triangleFree tri x xy xz yz) ?_)
    intro v hv
    refine ⟨fun edge => disjoint_left.mp (dis xy) hv (mem_inter.mpr ⟨sub x hv,(G.mem_neighborFinset _ _).mpr edge⟩),
      fun edge => disjoint_left.mp (dis xz) hv (mem_inter.mpr ⟨sub x hv,(G.mem_neighborFinset _ _).mpr edge⟩)⟩
  · have uniq (x) (hx : x ∈ T) (y) (hy : y ∈ T) (z) (hz : z ∈ T)
        (xy : G.Adj x y) (xz : G.Adj x z) : y=z := by
      by_contra ne
      exact path ⟨x,hx,y,hy,z,hz,ne,xy,xz⟩
    obtain ⟨e,_,matching⟩ := matching_order G 5 T nT uniq
    have holes : ∀ i j : Fin 11, Target.Adj i j → i.val/2 ≠ j.val/2 := by decide +kernel
    let f : Target →g Gᶜ := {toFun := e, map_rel' := fun {i j} h =>
      ⟨e.injective.ne h.ne, fun edge => holes i j h (matching i j edge)⟩}
    exact no ⟨f.toCopy e.injective⟩

/-- Every red independent set in a target-avoiding triangle-free order-21 host has size ≤ 9. -/
theorem independence_le_nine (n : Fintype.card α = 21) (tri : G.CliqueFree 3)
    (avoid : ¬ Target ⊑ Gᶜ) (I : Finset α) (free : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) : I.card ≤ 9 := by
  by_contra! large
  obtain ⟨S,sub,card⟩ := exists_subset_card_eq (show 10 ≤ I.card by omega)
  exact avoid (forced G n tri S card (fun x hx y hy => free x (sub hx) y (sub hy)))

/-- The same obstruction also has red maximum degree at most nine. -/
theorem degree_le_nine (n : Fintype.card α = 21) (tri : G.CliqueFree 3)
    (avoid : ¬ Target ⊑ Gᶜ) (v : α) : G.degree v ≤ 9 := by
  rw [← G.card_neighborFinset_eq_degree]
  apply independence_le_nine G n tri avoid
  intro x hx y hy edge
  exact G.isIndepSet_neighborSet_of_triangleFree tri v
    ((G.mem_neighborFinset v x).mp hx) ((G.mem_neighborFinset v y).mp hy) edge.ne edge

end TenClique
end FirstBipartite
#print axioms FirstBipartite.TenClique.forced
#print axioms FirstBipartite.TenClique.independence_le_nine
#print axioms FirstBipartite.TenClique.degree_le_nine
