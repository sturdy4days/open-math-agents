import OddTreeGeometry

/-! A one-edge-deficient blue clique on 2(s+1)+1 vertices in a triangle-free red graph
on 4(s+1)+3 vertices forces the complement of a degree-(s+1) star with one leaf extended. -/
namespace OddContact
open SimpleGraph ContactPerm

private theorem tree_inside (s : Nat) (i j : Fin (n s))
    (h : (BlueTree s).Adj i.castSucc j.castSucc) : ¬(i∈E s ∧ j∈E s) :=
  fun pair => h.2 (Or.inl pair)

private theorem tree_center (s : Nat) (i : Fin (n s))
    (h : (BlueTree s).Adj i.castSucc (Fin.last (n s))) : ¬leaf s i.val :=
  fun yes => h.2 (Or.inr (Or.inr ⟨rfl,yes⟩))

theorem red_only (s : Nat) {V : Type*} (C : SimpleGraph V) (b : (Anchor s).Copy Cᶜ) {i j : Fin (n s)}
    (red : C.Adj (b i) (b j)) : i∈E s ∧ j∈E s := by
  by_contra no
  have ne : i≠j := fun h => red.ne (congrArg b h)
  exact (b.toHom.map_adj (show (Anchor s).Adj i j from ⟨ne,no⟩)).2 red

theorem end_bound (s : Nat) {V : Type*} (C : SimpleGraph V) (tri : C.CliqueFree 3) (b : Fin (n s) ↪ V)
    (red : C.Adj (b 0) (b 1)) (z : V) : count (fun i : E s => C.Adj z (b i.val)) ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra different
  have ne : i.val ≠ j.val := fun h => different (Subtype.ext h)
  have eqs := ends s i.val j.val i.property j.property ne
  have r : C.Adj (b i.val) (b j.val) := by
    rcases eqs with ⟨h,k⟩|⟨h,k⟩
    · simpa [h,k] using red
    · simpa [h,k] using red.symm
  exact (C.isIndepSet_neighborSet_of_triangleFree tri z (Finset.mem_filter.mp hi).2
    (Finset.mem_filter.mp hj).2 r.ne) r

theorem extend (s : Nat) {V : Type*} (C : SimpleGraph V) (b : Fin (n s) ↪ V) {z : V} (outside : z∉Set.range b)
    (e : Equiv.Perm (Fin (n s))) (inside : ∀ i j, C.Adj (b i) (b j) → e i∈E s ∧ e j∈E s)
    (center : ∀ i, C.Adj z (b i) → leaf s (e i).val) : BlueTree s ⊑ Cᶜ := by
  let a := e.symm.toEmbedding.trans b
  have off : z∉Set.range a := by
    rintro ⟨i,hi⟩
    exact outside ⟨e.symm i,hi⟩
  let f := Fin.Embedding.snoc a off
  have first (i : Fin (n s)) : f i.castSucc = b (e.symm i) := Fin.Embedding.snoc_castSucc
  have last : f (Fin.last (n s)) = z := Fin.Embedding.snoc_last
  refine ⟨⟨⟨f,?_⟩,f.injective⟩⟩
  intro i j blue
  refine ⟨f.injective.ne blue.ne,?_⟩
  revert blue
  refine Fin.lastCases ?_ (fun u => ?_) i
  · refine Fin.lastCases (fun h => h.ne rfl |>.elim) (fun v h red => ?_) j
    rw [last,first v] at red
    exact tree_center s v h.symm (by simpa using center (e.symm v) red)
  · refine Fin.lastCases (fun h red => ?_) (fun v h red => ?_) j
    · rw [first u,last] at red
      exact tree_center s u h (by simpa using center (e.symm u) red.symm)
    · rw [first u,first v] at red
      exact tree_inside s u v h (by simpa using inside (e.symm u) (e.symm v) red)

theorem from_exterior_edge (s : Nat) {V : Type*} (C : SimpleGraph V) (tri : C.CliqueFree 3)
    (b : (Anchor s).Copy Cᶜ) {x y : V} (ox : x∉Set.range b) (oy : y∉Set.range b)
    (red : C.Adj x y) : BlueTree s ⊑ Cᶜ := by
  classical
  by_cases anchorRed : C.Adj (b 0) (b 1)
  · let O := ((E s)ᶜ : Set (Fin (n s)))
    have sep := separate C tri (fun i : O => b i.val) red
    have size : Fintype.card O=2*s+1 := outside_size s
    rw [size] at sep
    have small : count (fun i : O => C.Adj x (b i.val)) ≤ s ∨ count (fun i : O => C.Adj y (b i.val)) ≤ s := by omega
    have use (z : V) (out : z∉Set.range b) (h : count (fun i : O => C.Adj z (b i.val)) ≤ s) : BlueTree s ⊑ Cᶜ := by
      let p (i : Fin (n s)) := C.Adj z (b i)
      let q (i : Fin (n s)) := leaf s i.val
      obtain ⟨ei,hi⟩ := place (fun i : E s => p i.val) (fun i : E s => q i.val)
        ((end_bound s C tri b.toEmbedding anchorRed z).trans_eq (cap_inside s).symm)
      obtain ⟨eo,ho⟩ := place (fun i : O => p i.val) (fun i : O => q i.val)
        (h.trans_eq (cap_outside s).symm)
      obtain ⟨e,part,hit⟩ := glue (E s) p q ei eo hi ho
      apply extend s C b.toEmbedding out e _ hit
      intro i j hred
      have hp := red_only s C b hred
      exact ⟨(part i).2 hp.1,(part j).2 hp.2⟩
    exact small.elim (use x ox) (use y oy)
  · have sep := separate C tri b red
    rw [Fintype.card_fin] at sep
    change _ ≤ 2*s+3 at sep
    have small : count (fun i => C.Adj x (b i)) ≤ s+1 ∨ count (fun i => C.Adj y (b i)) ≤ s+1 := by omega
    have use (z : V) (out : z∉Set.range b) (h : count (fun i => C.Adj z (b i)) ≤ s+1) : BlueTree s ⊑ Cᶜ := by
      obtain ⟨e,hit⟩ := place (fun i => C.Adj z (b i)) (fun i => leaf s i.val) (h.trans_eq (cap_all s).symm)
      apply extend s C b.toEmbedding out e _ hit
      intro i j hred
      have hp := red_only s C b hred
      have ne : i≠j := fun eq => hred.ne (congrArg b eq)
      have alternatives : (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) := ends s i j hp.1 hp.2 ne
      rcases alternatives with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (anchorRed hred).elim
      · exact (anchorRed hred.symm).elim
    exact small.elim (use x ox) (use y oy)

/-- A blue odd clique with one edge removed forces the blue complement of the extended star. -/
theorem from_anchor (s : Nat) (C : SimpleGraph (Fin (2*n s+1))) (tri : C.CliqueFree 3) (anchor : Anchor s ⊑ Cᶜ) :
    BlueTree s ⊑ Cᶜ := by
  classical
  obtain ⟨b⟩ := anchor
  by_cases pair : ∃ x∉Set.range b, ∃ y∉Set.range b, C.Adj x y
  · obtain ⟨x,ox,y,oy,h⟩ := pair
    exact from_exterior_edge s C tri b ox oy h
  · let S := Set.range b
    let U := (Sᶜ : Set (Fin (2*n s+1)))
    have ns : Fintype.card S=n s :=
      (Fintype.card_congr (Equiv.ofInjective b b.injective)).symm.trans (Fintype.card_fin _)
    have nu : Fintype.card U=n s+1 := by
      rw [show Fintype.card U=Fintype.card (Fin (2*n s+1))-Fintype.card S from Fintype.card_subtype_compl _,
          Fintype.card_fin,ns]
      omega
    let e : Fin (n s+1) ≃ U := Fintype.equivOfCardEq (by simpa using nu.symm)
    let f := e.toEmbedding.trans (Function.Embedding.subtype U)
    refine ⟨⟨⟨f,?_⟩,f.injective⟩⟩
    intro i j edge
    exact ⟨f.injective.ne edge.ne,fun red => pair ⟨_,(e i).2,_,(e j).2,red⟩⟩

/-- Any target of order 2(s+1)+2 whose complement contains this extended star is forced. -/
theorem target_from_anchor (s : Nat) (G : SimpleGraph (Fin (n s+1))) (tree : (BlueTree s)ᶜ ⊑ Gᶜ)
    (C : SimpleGraph (Fin (2*n s+1))) (tri : C.CliqueFree 3) (anchor : Anchor s ⊑ Cᶜ) : G ⊑ Cᶜ := by
  obtain ⟨b⟩ := tree
  let e := Equiv.ofBijective b (Finite.injective_iff_bijective.mp b.injective)
  have fit : G ⊑ BlueTree s := by
    refine ⟨⟨⟨e.symm.toEmbedding,?_⟩,e.symm.injective⟩⟩
    intro i j adj
    by_contra missing
    have red : (BlueTree s)ᶜ.Adj (e.symm i) (e.symm j) := ⟨e.symm.injective.ne adj.ne,missing⟩
    have forbid := (b.toHom.map_adj red).2
    apply forbid
    change G.Adj (e (e.symm i)) (e (e.symm j))
    simpa using adj
  exact fit.trans (from_anchor s C tri anchor)

end OddContact
#print axioms OddContact.from_exterior_edge
#print axioms OddContact.from_anchor
#print axioms OddContact.target_from_anchor
