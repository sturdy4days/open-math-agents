import ActualDesign
import SupportedRank
import Submission

/-!
# The real three-entry design-matrix estimate implies the registered planar H1

In Corollary 1.4 of Dvir, Saraf and Wigderson, *Improved rank bounds for design
matrices and a new proof of Kelly's theorem* (arXiv:1211.0330), substitute
row sparsity 3 and column-pair overlap 1. The bound below is the stronger
of the two bounds in that corollary, stated over the reals and cleared of
denominators. The implication includes unused ambient points and empty support.
-/

namespace TripleClosure
open EuclideanGeometry Finset
open scoped Classical

theorem planar_H1_of_design_rank
    (dsw : ∀ (E V : Type) [Fintype E] [Fintype V] (M : Matrix E V ℝ) (k : ℕ),
      0 < k →
      (∀ e, (univ.filter fun i => M e i ≠ 0).card ≤ 3) →
      (∀ i, k ≤ (univ.filter fun e => M e i ≠ 0).card) →
      (∀ i j : V, i ≠ j → (univ.filter fun e => M e i ≠ 0 ∧ M e j ≠ 0).card ≤ 1) →
      k * Fintype.card V ≤ (k + 6) * M.rank) :
    OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R1.H1 := by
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
  refine supported_from_design S x y z t k (fun e =>
    ⟨fun h => (sep e).1 (congrArg Subtype.val h),
     fun h => (sep e).2.1 (congrArg Subtype.val h),
     fun h => (sep e).2.2 (congrArg Subtype.val h)⟩) ?_ ?_ ?_ ?_ K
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
  · intro M rows cols overlaps
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have fromPaper := dsw T S M k hk (fun e => (rows e).le) cols overlaps
      have width : M.rank ≤ S.card := by simpa only [Fintype.card_coe] using M.rank_le_card_width
      simp only [Fintype.card_coe,Nat.add_mul] at fromPaper
      exact fromPaper.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 6 width) _)

#print axioms planar_H1_of_design_rank
end TripleClosure
