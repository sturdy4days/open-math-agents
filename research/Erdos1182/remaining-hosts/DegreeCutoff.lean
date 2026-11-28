import RangeBase

/-!
# Red degree cutoffs for the remaining dense templates of Erdős 1182

The independent-set and star-embedding lemmas below are from @KoaOkano's
verified high-degree proof in OMA #13543. The general equivalence with
the R2 host certificate and the five order-eleven and order-twelve
specializations are proved here.
-/

namespace BBHDegreeCutoff
open SimpleGraph
open scoped Classical

private def Found {n N : ℕ} (m : ℕ) (C : SimpleGraph (Fin N)) : Prop :=
  ∃ f : Fin n ↪ Fin N, ∀ i j, i < j →
    m.testBit (i.val*n+j.val) = false → ¬ C.Adj (f i) (f j)

private def missing {n : ℕ} (m : ℕ) (i j : Fin n) : Bool :=
  m.testBit ((min i j).val*n+(max i j).val)

private def holes {n : ℕ} (m : ℕ) (p : Fin n) : Finset {i : Fin n // i ≠ p} :=
  Finset.univ.filter fun i => missing m p i.1

private theorem independent {n N m : ℕ} {C : SimpleGraph (Fin N)}
    (S : Finset (Fin N)) (card : n ≤ S.card) (ind : C.IsIndepSet (S : Set _)) :
    Found (n:=n) m C := by
  classical
  obtain ⟨A, sub, eq⟩ := Finset.exists_subset_card_eq card
  let e : Fin n ≃ A := Fintype.equivOfCardEq (by simp [eq])
  let f : Fin n ↪ Fin N := e.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨f,?_⟩
  intro i j _ _ adj
  exact ind (sub (e i).2) (sub (e j).2) adj.ne adj

private theorem star {n N m : ℕ} (p : Fin n) (C : SimpleGraph (Fin N))
    (S : Finset (Fin N)) (size : S.card+1=n) (ind : C.IsIndepSet (S : Set _))
    (y : Fin N) (out : y ∉ S)
    (few : (S.filter (C.Adj y)).card ≤ (holes m p).card) : Found (n:=n) m C := by
  classical
  let A := {i : Fin n // i ≠ p}
  let e : A ≃ S := Fintype.equivOfCardEq (by
    change Fintype.card {i : Fin n // ¬ i=p} = _
    rw [Fintype.card_subtype_compl]
    simp
    omega)
  let contacts : Finset A := Finset.univ.filter fun i => C.Adj y (e i).1
  have bound : contacts.card ≤ (S.filter (C.Adj y)).card := by
    apply Finset.card_le_card_of_injOn (fun i : A => (e i).1)
    · intro i hi
      exact Finset.mem_filter.mpr ⟨(e i).2,(Finset.mem_filter.mp hi).2⟩
    · exact (Subtype.val_injective.comp e.injective).injOn
  obtain ⟨selected,sub,num⟩ := Finset.exists_subset_card_eq (bound.trans few)
  obtain ⟨perm,eq⟩ := Equiv.Perm.exists_map_finset_eq contacts selected num.symm
  let place (i : A) := (e (perm.symm i)).1
  have inS (i : A) : place i ∈ S := (e _).2
  have allowed (i : A) (adj : C.Adj y (place i)) : missing m p i.1=true := by
    have hit : perm.symm i ∈ contacts := Finset.mem_filter.mpr ⟨Finset.mem_univ _,adj⟩
    have chosen : i ∈ selected := eq ▸ Finset.mem_map.mpr ⟨perm.symm i,hit,perm.apply_symm_apply i⟩
    exact (Finset.mem_filter.mp (sub chosen)).2
  let put (i : Fin n) := if h : i=p then y else place ⟨i,h⟩
  have inj : Function.Injective put := by
    intro i j h
    by_cases hi : i=p <;> by_cases hj : j=p
    · exact hi.trans hj.symm
    · simp only [put,dif_pos hi,dif_neg hj] at h
      exact (out (h ▸ inS ⟨j,hj⟩)).elim
    · simp only [put,dif_neg hi,dif_pos hj] at h
      exact (out (h ▸ inS ⟨i,hi⟩)).elim
    · simp only [put,dif_neg hi,dif_neg hj] at h
      exact congrArg Subtype.val (perm.symm.injective (e.injective (Subtype.ext h)))
  refine ⟨⟨put,inj⟩,?_⟩
  intro i j lt no adj
  change C.Adj (put i) (put j) at adj
  have absent : missing m i j=false := by simpa [missing,min_eq_left lt.le,max_eq_right lt.le] using no
  by_cases hi : i=p
  · subst i
    have hj : j≠p := lt.ne'
    simp only [put,dif_pos rfl,dif_neg hj] at adj
    simpa [absent] using allowed ⟨j,hj⟩ adj
  by_cases hj : j=p
  · subst j
    simp only [put,dif_neg hi,dif_pos rfl] at adj
    have yes := allowed ⟨i,hi⟩ adj.symm
    have present : missing m i p=true := by
      simpa only [missing,min_comm p i,max_comm p i] using yes
    simp [absent] at present
  · simp only [put,dif_neg hi,dif_neg hj] at adj
    exact ind (inS ⟨i,hi⟩) (inS ⟨j,hj⟩) adj.ne adj

/-- The clique comes from any red-independent set, including the neighborhood used in #13543. -/
private theorem from_independent {n m : ℕ} (p : Fin n) (threshold : n ≤ 2*(holes m p).card+2)
    (C : SimpleGraph (Fin (2*n-1))) (ht : C.CliqueFree 3)
    (S : Finset (Fin (2*n-1))) (ind : C.IsIndepSet (S : Set _))
    (high : n ≤ S.card+1) : Found (n:=n) m C := by
  classical
  by_cases many : n ≤ S.card
  · exact independent S many ind
  have exactSize : S.card+1=n := by omega
  by_cases good : ∃ y ∉ S, (S.filter (C.Adj y)).card ≤ (holes m p).card
  · obtain ⟨y,out,few⟩ := good
    exact star p C S exactSize ind y out few
  push Not at good
  have outside : C.IsIndepSet (Sᶜ : Finset _) := by
    intro x hx y hy ne adj
    let a := S.filter (C.Adj x)
    let b := S.filter (C.Adj y)
    have dis : Disjoint a b := by
      apply Finset.disjoint_left.mpr
      intro z hxz hyz
      exact C.isIndepSet_neighborSet_of_triangleFree ht z
        (Finset.mem_filter.mp hxz).2.symm (Finset.mem_filter.mp hyz).2.symm ne adj
    have total : a.card+b.card ≤ S.card := by
      rw [← Finset.card_union_of_disjoint dis]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have ax : (holes m p).card < a.card := good x (Finset.mem_compl.mp hx)
    have by' : (holes m p).card < b.card := good y (Finset.mem_compl.mp hy)
    omega
  apply independent Sᶜ _ outside
  rw [Finset.card_compl,Fintype.card_fin]
  omega


private theorem highDegree {n m : ℕ} (p : Fin n) (threshold : n ≤ 2*(holes m p).card+2)
    (C : SimpleGraph (Fin (2*n-1))) (ht : C.CliqueFree 3) (v : Fin (2*n-1))
    (high : n ≤ C.degree v+1) : Found (n:=n) m C := by
  apply from_independent p threshold C ht (C.neighborFinset v)
  · simpa using C.isIndepSet_neighborSet_of_triangleFree ht v
  · rwa [C.card_neighborFinset_eq_degree]

private theorem found_iff {n N m : ℕ} (C : SimpleGraph (Fin N)) :
    Found (n:=n) m C ↔ BBHRange.template n m ⊑ Cᶜ := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨⟨⟨f,?_⟩,f.injective⟩⟩
    intro i j e
    have no (a b : Fin n) (lt : a < b) (edge : (BBHRange.template n m).Adj a b) :
        ¬ C.Adj (f a) (f b) := by
      apply hf a b lt
      simpa only [min_eq_left lt.le,max_eq_right lt.le] using edge.2
    refine ⟨f.injective.ne e.ne,?_⟩
    rcases lt_or_gt_of_ne e.ne with lt|gt
    · exact no i j lt e
    · exact fun y => (no j i gt e.symm) y.symm
  · rintro ⟨f⟩
    refine ⟨f.toEmbedding,fun i j lt no => ?_⟩
    have h : (BBHRange.template n m).Adj i j := ⟨lt.ne,by
      simpa only [min_eq_left lt.le,max_eq_right lt.le] using no⟩
    exact (f.toHom.map_adj h).2

/-- Check only triangle-free hosts whose maximum degree is at most n−2. -/
def bounded (n m : ℕ) : Prop := ∀ C : SimpleGraph (Fin (2*n-1)), C.CliqueFree 3 →
  (∀ v, C.degree v ≤ n-2) → BBHRange.template n m ⊑ Cᶜ

private theorem cutoff {n m : ℕ} (hn : 2 ≤ n) (p : Fin n) (enough : n ≤ 2*(holes m p).card+2) :
    BBHRange.Cert n m ↔ bounded n m := by
  constructor
  · intro cert C tri _
    exact BBHFinite.covers _ _ cert C tri
  · intro limited
    apply BBHFinite.certificate_of_universal (by omega)
    intro C tri
    by_cases large : ∃ v, n ≤ C.degree v+1
    · obtain ⟨v,hv⟩ := large
      exact (found_iff C).mp (highDegree p enough C tri v hv)
    · exact limited C tri fun v => by
        have h : ¬ n ≤ C.degree v+1 := fun hv => large ⟨v,hv⟩
        omega

/-- A red-independent set of order n−1 already supplies the target. -/
def bounded_independence (n m : ℕ) : Prop := ∀ C : SimpleGraph (Fin (2*n-1)), C.CliqueFree 3 →
  (∀ S : Finset (Fin (2*n-1)), C.IsIndepSet (S : Set _) → S.card ≤ n-2) → BBHRange.template n m ⊑ Cᶜ

private theorem independence_cutoff {n m : ℕ} (hn : 2 ≤ n) (p : Fin n) (enough : n ≤ 2*(holes m p).card+2) :
    BBHRange.Cert n m ↔ bounded_independence n m := by
  constructor
  · intro cert C tri _
    exact BBHFinite.covers _ _ cert C tri
  · intro limited
    apply BBHFinite.certificate_of_universal (by omega)
    intro C tri
    by_cases large : ∃ S : Finset (Fin (2*n-1)), C.IsIndepSet (S : Set _) ∧ n ≤ S.card+1
    · obtain ⟨S,ind,card⟩ := large
      exact (found_iff C).mp (from_independent p enough C tri S ind card)
    · apply limited C tri
      intro S ind
      have h : ¬ n ≤ S.card+1 := fun card => large ⟨S,ind,card⟩
      omega

theorem eleven_secondary : BBHRange.Cert 11 9444734656926049394710 ↔ bounded 11 9444734656926049394710 :=
  cutoff (by decide) 2 (by decide +kernel)

theorem twelve_first : BBHRange.Cert 12 14855280693082744087392632874 ↔ bounded 12 14855280693082744087392632874 :=
  cutoff (by decide) 3 (by decide +kernel)

theorem twelve_second : BBHRange.Cert 12 4951760378943817067685560330 ↔ bounded 12 4951760378943817067685560330 :=
  cutoff (by decide) 2 (by decide +kernel)

theorem twelve_third : BBHRange.Cert 12 604831853708092460023990 ↔ bounded 12 604831853708092460023990 :=
  cutoff (by decide) 0 (by decide +kernel)

theorem twelve_fourth : BBHRange.Cert 12 40564825856395375891792278241302 ↔ bounded 12 40564825856395375891792278241302 :=
  cutoff (by decide) 1 (by decide +kernel)

theorem eleven_secondary_independence : BBHRange.Cert 11 9444734656926049394710 ↔ bounded_independence 11 9444734656926049394710 :=
  independence_cutoff (by decide) 2 (by decide +kernel)

theorem twelve_first_independence : BBHRange.Cert 12 14855280693082744087392632874 ↔ bounded_independence 12 14855280693082744087392632874 :=
  independence_cutoff (by decide) 3 (by decide +kernel)

theorem twelve_second_independence : BBHRange.Cert 12 4951760378943817067685560330 ↔ bounded_independence 12 4951760378943817067685560330 :=
  independence_cutoff (by decide) 2 (by decide +kernel)

theorem twelve_third_independence : BBHRange.Cert 12 604831853708092460023990 ↔ bounded_independence 12 604831853708092460023990 :=
  independence_cutoff (by decide) 0 (by decide +kernel)

theorem twelve_fourth_independence : BBHRange.Cert 12 40564825856395375891792278241302 ↔ bounded_independence 12 40564825856395375891792278241302 :=
  independence_cutoff (by decide) 1 (by decide +kernel)

end BBHDegreeCutoff
#print axioms BBHDegreeCutoff.eleven_secondary
#print axioms BBHDegreeCutoff.twelve_first
#print axioms BBHDegreeCutoff.twelve_second
#print axioms BBHDegreeCutoff.twelve_third
#print axioms BBHDegreeCutoff.twelve_fourth
#print axioms BBHDegreeCutoff.eleven_secondary_independence
#print axioms BBHDegreeCutoff.twelve_first_independence
#print axioms BBHDegreeCutoff.twelve_second_independence
#print axioms BBHDegreeCutoff.twelve_third_independence
#print axioms BBHDegreeCutoff.twelve_fourth_independence
