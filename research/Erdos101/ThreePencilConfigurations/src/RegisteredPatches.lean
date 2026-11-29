import PlanarPatches

/-! The disjoint patches and their seven-point sizes specialized to the
three individual centers and the side exclusions of the registered problem. -/

namespace PencilPacking
open EuclideanGeometry Finset
open scoped Classical

theorem registered_patches {S W : Finset ℝ²} {q1 q2 q3 : ℝ²}
    (sw : W⊆S) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (c1 : q1∈S) (c2 : q2∈S) (c3 : q3∈S)
    (triangle : ¬Collinear ℝ ({q1,q2,q3} : Set ℝ²))
    (incident : ∀p∈W, p∉line[ℝ,q1,q2] ∧ p∉line[ℝ,q2,q3] ∧ p∉line[ℝ,q3,q1] ∧
      line[ℝ,q1,p]∈linesWithPointsFor 4 (S:Set ℝ²) ∧
      line[ℝ,q2,p]∈linesWithPointsFor 4 (S:Set ℝ²) ∧
      line[ℝ,q3,p]∈linesWithPointsFor 4 (S:Set ℝ²)) :
    let q := ![q1,q2,q3]
    let X := S.filter (fun x => ∀i, x≠q i)
    let P := fun p => X.filter (fun x => ∃ i, line[ℝ,q i,x]=line[ℝ,q i,p])
    ∃ U⊆W, W.card≤31*U.card ∧ (U:Set ℝ²).PairwiseDisjoint P ∧
      (∀p∈U, (P p).card=7) ∧ ∀i : Fin 3, (U:Set ℝ²).InjOn (fun p => line[ℝ,q i,p]) := by
  classical
  let q := ![q1,q2,q3]
  let X := noncenters S q
  let f (i : Fin 3) (p : ℝ²) := line[ℝ,q i,p]
  let P := patch X f
  change ∃ U⊆W, W.card≤31*U.card ∧ (U:Set ℝ²).PairwiseDisjoint P ∧
      (∀p∈U, (P p).card=7) ∧ ∀i, (U:Set ℝ²).InjOn (f i)
  have cs (i : Fin 3) : q i∈S := by fin_cases i <;> first | exact c1 | exact c2 | exact c3
  have c12 := ne₁₂_of_not_collinear triangle
  have c13 := ne₁₃_of_not_collinear triangle
  have c23 := ne₂₃_of_not_collinear triangle
  have ci : Function.Injective q := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [q]
  have off {p : ℝ²} (hp:p∈W) (i j : Fin 3) (ne:i≠j) : p ∉ line[ℝ,q i,q j] := by
    obtain ⟨h1,h2,h3,_⟩ := incident p hp
    have h1' : p∉line[ℝ,q2,q1] := by rwa [Set.pair_comm]
    have h2' : p∉line[ℝ,q3,q2] := by rwa [Set.pair_comm]
    have h3' : p∉line[ℝ,q1,q3] := by rwa [Set.pair_comm]
    fin_cases i <;> fin_cases j <;> first
    | exact (ne rfl).elim
    | exact h1
    | exact h2
    | exact h3
    | exact h1'
    | exact h2'
    | exact h3'
  have away (p : ℝ²) (hp : p∈W) (i : Fin 3) : p≠q i := by
    have side {j : Fin 3} (ne : i≠j) (e : p=q i) : False :=
      off hp i j ne (e ▸ left_mem_affineSpan_pair ℝ (q i) (q j))
    fin_cases i
    · exact side (j:=1) (by decide)
    · exact side (j:=2) (by decide)
    · exact side (j:=0) (by decide)
  have sub : W⊆X := fun _ h => mem_filter.mpr ⟨sw h,away _ h⟩
  have others {p : ℝ²} (hp : p∈W) (i j : Fin 3) (ne : i≠j) : q j∉f i p := by
    intro on
    have eq := affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ (q i) p)
      on (fun h => ne (ci h))
    exact off hp i j ne (eq ▸ right_mem_affineSpan_pair ..)
  have rich {p : ℝ²} (hp : p∈W) (i : Fin 3) : f i p∈linesWithPointsFor 4 (S:Set ℝ²) := by
    obtain ⟨_,_,_,r1,r2,r3⟩ := incident p hp
    fin_cases i <;> first | exact r1 | exact r2 | exact r3
  have rays {p : ℝ²} (hp:p∈W) : Function.Injective (fun i => f i p) := by
    intro i j eq
    by_contra ne
    apply others hp i j ne
    change f i p = f j p at eq
    rw [eq]
    exact left_mem_affineSpan_pair ..
  obtain ⟨U,uw,sep,count⟩ := planar_disjoint q cap cs sub
  have equation : P=focalPatch S q := patch_eq_focal S q
  rw [←equation] at sep
  refine ⟨U,uw,count,sep,fun p hp => ?_,?_⟩
  · rw [equation]
    exact patch_card_seven q cs (sub (uw hp)) (rich (uw hp)) (others (uw hp)) (rays (uw hp))
  · intro i p hp r hr eq
    by_contra ne
    have spec (p : ℝ²) (hp:p∈U) : p∈P p := mem_filter.mpr ⟨sub (uw hp),0,rfl⟩
    apply (disjoint_left.mp (sep hp hr ne)) (spec p hp)
    exact mem_filter.mpr ⟨sub (uw hp),i,eq⟩

#print axioms registered_patches
end PencilPacking
