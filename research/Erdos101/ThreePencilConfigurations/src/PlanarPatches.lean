import PencilPacking
import FormalConjectures.ErdosProblems.«101»

/-! Disjoint seven-point patches of three four-rich pencils in the real plane. -/

namespace PencilPacking
open EuclideanGeometry Finset
open scoped Classical

noncomputable def noncenters (S : Finset ℝ²) (q : Fin 3 → ℝ²) :=
  S.filter (fun x => ∀ i, x ≠ q i)

noncomputable def focalPatch (S : Finset ℝ²) (q : Fin 3 → ℝ²) (p : ℝ²) :=
  (noncenters S q).filter (fun x => ∃ i, x ∈ line[ℝ, q i, p])

private theorem line_cap {S : Finset ℝ²} (cap : NonCollinearFor 5 (S : Set ℝ²)) (u v : ℝ²) :
    (S.filter (fun x => x∈line[ℝ,u,v])).card ≤ 4 := by
  classical
  by_contra! large
  obtain ⟨T,sub,size⟩ := Finset.exists_subset_card_eq (show 5 ≤ (S.filter (fun x => x∈line[ℝ,u,v])).card by omega)
  have inside : (T : Set ℝ²) ⊆ (line[ℝ,u,v] : Set ℝ²) :=
    fun _ hx => (mem_filter.mp (sub hx)).2
  have col : Collinear ℝ (line[ℝ,u,v] : Set ℝ²) := by
    rw [collinear_iff_rank_le_one, ← AffineSubspace.direction_eq_vectorSpan, direction_affineSpan]
    exact collinear_pair ℝ u v
  exact cap T (coe_subset.mpr (sub.trans (filter_subset ..))) T.finite_toSet
    (by simpa only [Set.ncard_coe_finset] using size) (col.subset inside)

private theorem ray_eq {p r c : ℝ²} (rc : r≠c) :
    line[ℝ,c,r]=line[ℝ,c,p] ↔ r∈line[ℝ,c,p] := by
  refine ⟨fun h => h ▸ right_mem_affineSpan_pair ℝ c r,fun h => ?_⟩
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ c p) h rc.symm

theorem patch_eq_focal (S : Finset ℝ²) (q : Fin 3 → ℝ²) :
    patch (noncenters S q) (fun i p => line[ℝ,q i,p]) = focalPatch S q := by
  funext p
  ext r
  simp only [patch,focalPatch,mem_filter]
  refine and_congr_right (fun hr => ?_)
  have neq := (mem_filter.mp hr).2
  exact exists_congr (fun i => ray_eq (neq i))

/-- After retaining at least one in 31 witnesses, even non-witness points of
the three selected lines are disjoint between the retained witnesses. -/
theorem planar_disjoint {S W : Finset ℝ²} (q : Fin 3 → ℝ²)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (centers : ∀i, q i ∈ S)
    (sub : W⊆noncenters S q) :
    ∃ U ⊆ W, (U : Set ℝ²).PairwiseDisjoint (focalPatch S q) ∧ W.card≤31*U.card := by
  classical
  let X := noncenters S q
  let f (i : Fin 3) (p : ℝ²) := line[ℝ,q i,p]
  have fiber (i : Fin 3) (p : ℝ²) (_ : p∈X) : (X.filter (fun x => f i x = f i p)).card≤3 := by
    let T := X.filter (fun x => f i x = f i p)
    have out : q i ∉ T := by
      intro mem
      exact (mem_filter.mp (mem_filter.mp mem).1).2 i rfl
    have included : insert (q i) T ⊆ S.filter (fun x => x∈line[ℝ,q i,p]) := by
      apply insert_subset
      · exact mem_filter.mpr ⟨centers i,left_mem_affineSpan_pair ..⟩
      · intro x hx
        obtain ⟨mem,eq⟩ := mem_filter.mp hx
        obtain ⟨xm,xc⟩ := mem_filter.mp mem
        exact mem_filter.mpr ⟨xm,(ray_eq (xc i)).mp eq⟩
    have count := (card_le_card included).trans (line_cap cap _ _)
    rw [card_insert_of_notMem out] at count
    change T.card ≤ 3
    omega
  obtain ⟨U,us,pairwise,bound⟩ := disjoint_patches sub f fiber
  exact ⟨U,us,patch_eq_focal S q ▸ pairwise,bound⟩

/-- Every individual rich, nondegenerate three-pencil patch consists of
the witness and two additional points on each of its three focal lines. -/
theorem patch_card_seven {S : Finset ℝ²} (q : Fin 3 → ℝ²) {p : ℝ²}
    (centers : ∀i, q i∈S) (pm : p∈noncenters S q)
    (rich : ∀i, line[ℝ,q i,p]∈linesWithPointsFor 4 (S:Set ℝ²))
    (noOther : ∀i j, i≠j → q j∉line[ℝ,q i,p])
    (distinct : Function.Injective (fun i => line[ℝ,q i,p])) :
    (focalPatch S q p).card=7 := by
  classical
  let X := noncenters S q
  let R (i : Fin 3) := X.filter (fun r => r∈line[ℝ,q i,p])
  let C (i : Fin 3) := (R i).erase p
  have rp (i : Fin 3) : p∈R i := mem_filter.mpr ⟨pm,right_mem_affineSpan_pair ..⟩
  have cSize (i : Fin 3) : (C i).card = 2 := by
    let L := line[ℝ,q i,p]
    let T := S.filter (fun r => r∈L)
    have trace : T.card=4 := by
      have eq : ((L : Set ℝ²) ∩ (S:Set ℝ²)) = (T : Set ℝ²) := by
        ext r
        simp [T,and_comm]
      have h := (rich i).2
      change ((L : Set ℝ²) ∩ (S:Set ℝ²)).ncard = 4 at h
      simpa only [eq,Set.ncard_coe_finset] using h
    have centerMem : q i∈T := mem_filter.mpr ⟨centers i,left_mem_affineSpan_pair ..⟩
    have rim : R i=T.erase (q i) := by
      ext r
      constructor
      · intro hr
        obtain ⟨rx,on⟩ := mem_filter.mp hr
        obtain ⟨rs,ne⟩ := mem_filter.mp rx
        exact mem_erase.mpr ⟨ne i,mem_filter.mpr ⟨rs,on⟩⟩
      · intro hr
        obtain ⟨ne,t⟩ := mem_erase.mp hr
        obtain ⟨rs,on⟩ := mem_filter.mp t
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨rs,?_⟩,on⟩
        intro j eq
        by_cases same : i=j
        · exact ne (same ▸ eq)
        · exact noOther i j same (eq ▸ on)
    have c := card_erase_add_one centerMem
    have d := card_erase_add_one (rp i)
    rw [←rim,trace] at c
    change ((R i).erase p).card=2
    omega
  have sep : (↑(univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint C := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro r hr hs
    obtain ⟨diff,ri⟩ := mem_erase.mp hr
    have rj := (mem_erase.mp hs).2
    have eqi := affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ (q i) p)
      (mem_filter.mp ri).2 diff.symm
    have eqj := affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ (q j) p)
      (mem_filter.mp rj).2 diff.symm
    exact ne (distinct (eqi.symm.trans eqj))
  have patchId : focalPatch S q p = insert p (univ.biUnion C) := by
    ext x
    constructor
    · intro h
      obtain ⟨xm,i,xi⟩ := mem_filter.mp h
      by_cases eq : x=p
      · exact mem_insert.mpr (Or.inl eq)
      · exact mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,mem_erase.mpr ⟨eq,mem_filter.mpr ⟨xm,xi⟩⟩⟩)
    · intro h
      rcases mem_insert.mp h with rfl | h
      · exact mem_filter.mpr ⟨pm,0,right_mem_affineSpan_pair ..⟩
      · obtain ⟨i,_,ci⟩ := mem_biUnion.mp h
        obtain ⟨xm,xi⟩ := mem_filter.mp (mem_erase.mp ci).2
        exact mem_filter.mpr ⟨xm,i,xi⟩
  have out : p∉univ.biUnion C := by
    intro m
    obtain ⟨i,_,h⟩ := mem_biUnion.mp m
    exact (mem_erase.mp h).1 rfl
  rw [patchId,card_insert_of_notMem out,card_biUnion sep]
  simp [cSize]

#print axioms planar_disjoint
#print axioms patch_card_seven
end PencilPacking
