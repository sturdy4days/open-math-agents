import SharpDesign
import ActualDesign
import SupportedRank

/-! The sharpened rank estimate bounds the dimension of the planar
interpolation spaces on active vertices. -/
namespace SharpDesign
open TripleClosure EuclideanGeometry Finset
open scoped Classical

private theorem supported_sharp {I E:Type} [Fintype E] [DecidableEq I]
    (S:Finset I) (x y z:E→↥S) (t:E→ℝ) (k:ℕ)
    (sep : ∀e,x e≠y e ∧ x e≠z e ∧ y e≠z e) (nondeg : ∀e,t e≠0 ∧ t e≠1)
    (degree : ∀i,k ≤ (univ.filter (fun e=>i∈vertices x y z e)).card)
    (linear : ∀e f i j, i≠j → i∈vertices x y z e → j∈vertices x y z e →
      i∈vertices x y z f → j∈vertices x y z f → e=f)
    (K:Submodule ℝ (I→ℝ)) (off : ∀u∈K,∀i∉S,u i=0)
    (on : ∀u∈K,∀e:E,u (z e)=(1-t e)*u (x e)+t e*u (y e)) :
    (k+2)*Module.finrank ℝ K ≤ 2*S.card := by
  obtain ⟨rows,cols,pairs⟩ := triple_design x y z t k sep nondeg degree linear
  have sharp := design_rank_two E S (matrix x y z t) k (fun e=>(rows e).le) cols pairs
  have split := rank_nullity x y z t
  simp only [Fintype.card_coe] at split sharp
  let d := Module.finrank ℝ (interpolationSpace (univ:Finset E) x y z t)
  have multiplied := congrArg ((k+2)*·) split
  simp only [Nat.mul_add] at multiplied
  have extra : (k+2)*d ≤ 2*S.card := by
    change (k+2)*Module.finrank ℝ (interpolationSpace (univ:Finset E) x y z t) ≤ _
    rw [Nat.add_mul (k:ℕ) 2 S.card] at multiplied
    omega
  exact (Nat.mul_le_mul_left (k+2) (supported_finrank S x y z t K off on)).trans extra

theorem planar_nullity :
  ∀ (W : Finset ℝ²) (T : Finset (W × W × W)) (t : T → ℝ) (k : ℕ),
    let v (e : W × W × W) : Finset W := {e.1,e.2.1,e.2.2}
    let S := T.biUnion v
    (∀ p ∈ S, k ≤ (T.filter (fun e => p ∈ v e)).card) →
    (∀ e : T, (v e).card = 3 ∧ ((e.val.2.2 : W) : ℝ²) =
      (1-t e) • (e.val.1 : ℝ²) + t e • (e.val.2.1 : ℝ²)) →
    (T : Set (W × W × W)).InjOn (fun e => line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]) →
    ∀ K : Submodule ℝ (W → ℝ), (∀ f, f ∈ K ↔
      (∀ p ∉ S, f p = 0) ∧ ∀ e : T,
        f e.val.2.2 = (1-t e)*f e.val.1 + t e*f e.val.2.1) →
    (k+2) * Module.finrank ℝ K ≤ 2 * S.card := by
  intro W T t k
  dsimp only
  intro degree geom inj K memK
  let v (e : W × W × W) : Finset W := {e.1,e.2.1,e.2.2}
  let S := T.biUnion v
  have active (e : T) : e.val.1 ∈ S ∧ e.val.2.1 ∈ S ∧ e.val.2.2 ∈ S := by
    have sub : v e.val ⊆ S := subset_biUnion_of_mem v e.property
    exact ⟨sub (by simp [v]),sub (by simp [v]),sub (by simp [v])⟩
  let x (e : T) : S := ⟨e.val.1,(active e).1⟩
  let y (e : T) : S := ⟨e.val.2.1,(active e).2.1⟩
  let z (e : T) : S := ⟨e.val.2.2,(active e).2.2⟩
  have sep (e : T) : e.val.1 ≠ e.val.2.1 ∧ e.val.1 ≠ e.val.2.2 ∧ e.val.2.1 ≠ e.val.2.2 := by
    have card : ({e.val.1,e.val.2.1,e.val.2.2} : Finset W).card = 3 := (geom e).1
    have small (a b : W) : ({a,b} : Finset W).card ≤ 2 := card_le_two
    refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
    · rw [h,insert_idem] at card
      exact (by omega : ¬ (3 ≤ 2)) (card ▸ small _ _)
    · rw [h,insert_comm,insert_eq_of_mem (mem_singleton_self _)] at card
      exact (by omega : ¬ (3 ≤ 2)) (card ▸ small _ _)
    · rw [h,insert_eq_of_mem (mem_singleton_self _)] at card
      exact (by omega : ¬ (3 ≤ 2)) (card ▸ small _ _)
  have ident (i : S) (e : T) : i ∈ vertices x y z e ↔ i.val ∈ v e.val := by
    simp only [vertices,v,mem_insert,mem_singleton]
    exact or_congr Subtype.ext_iff (or_congr Subtype.ext_iff Subtype.ext_iff)
  refine supported_sharp S x y z t k (fun e =>
    ⟨fun h => (sep e).1 (congrArg Subtype.val h),
     fun h => (sep e).2.1 (congrArg Subtype.val h),
     fun h => (sep e).2.2 (congrArg Subtype.val h)⟩) ?_ ?_ ?_ K
      (fun f hf => ((memK f).mp hf).1) (fun f hf => ((memK f).mp hf).2)
  · intro e
    constructor
    · intro eqn
      exact (sep e).2.1 (Subtype.ext (by simpa [eqn] using (geom e).2.symm))
    · intro eqn
      exact (sep e).2.2 (Subtype.ext (by simpa [eqn] using (geom e).2.symm))
  · intro i
    have count : (univ.filter (fun e : T => i ∈ vertices x y z e)).card =
        (T.filter (fun e => i.val ∈ v e)).card := by
      simp only [ident]
      change (T.attach.filter (fun e : T => i.val ∈ v e.val)).card = _
      rw [filter_attach (fun e => i.val ∈ v e),card_map,card_attach]
    exact count ▸ degree i.val i.property
  · intro e f i j diff ei ej fi fj
    apply Subtype.ext
    apply point_pair_unique inj (fun a h => ?_) e.val e.property f.val f.property i.val j.val
      (fun q => diff (Subtype.ext q)) ((ident _ _).mp ei) ((ident _ _).mp ej)
      ((ident _ _).mp fi) ((ident _ _).mp fj)
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    exact ⟨t ⟨a,h⟩,(AffineMap.lineMap_apply_module _ _ _).trans (geom ⟨a,h⟩).2.symm⟩

#print axioms planar_nullity
end SharpDesign
