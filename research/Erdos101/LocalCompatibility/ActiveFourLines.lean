import ActiveSaturation
import SecantLines

/-! A finite family of new four-point lines joins distinct pairs of active witnesses. -/
namespace BasisCapacity
open EuclideanGeometry Finset SecantSupply
open scoped Classical
open OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3

private theorem sat_subset {W B V:Finset ℝ²} (BW:B⊆W) (cap:NonCollinearFor 5 (W:Set ℝ²))
    (sub:V⊆eligible W B) : saturatedOn V B ⊆ saturatedPairs W B := by
  intro s hs
  obtain ⟨bs,sz⟩ := mem_filter.mp hs
  refine mem_filter.mpr ⟨bs,?_⟩
  have low : 2 ≤ ((eligible W B).filter (fun p=>p∈affineSpan ℝ (s:Set ℝ²))).card := by
    exact sz.ge.trans (card_le_card fun p h=>mem_filter.mpr ⟨sub (mem_filter.mp h).1,(mem_filter.mp h).2⟩)
  obtain ⟨sB,s2⟩ := mem_powersetCard.mp bs
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp s2
  simp only [coe_insert,coe_singleton]
  refine le_antisymm ((card_le_card ?_).trans (off_anchor_line_card_le_two BW cap
      (sB (mem_insert_self ..)) (sB (by simp)) ne)) ?_
  · intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
  · simpa only [coe_insert,coe_singleton] using low

theorem active_four_lines {W B : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    {C : ℕ} {η : ℝ} (hη:0<η) (hw:0<W.card) (cap:NonCollinearFor 5 (W:Set ℝ²))
    (BW:B⊆W) (small:(B.card:ℝ)^2 ≤ (C:ℝ)*W.card)
    (dense:η*(W.card:ℝ)^2 ≤ A.card) (support:rows W B A) :
    ∃ H : Finset (AffineSubspace ℝ ℝ²), Disjoint H A ∧
      (2*Real.sqrt (12*η) - (C:ℝ)/2)*(W.card:ℝ) < H.card ∧
      ∀ L∈H,L∈linesWithPointsFor 4 (W:Set ℝ²) ∧
        (B.filter fun p=>p∈L).card=2 ∧ ((activePoints W B A).filter fun p=>p∈L).card=2 := by
  let V := activePoints W B A
  let D := saturatedOn V B
  let span (s:Finset ℝ²) := affineSpan ℝ (s:Set ℝ²)
  let H := D.image span
  have into : D⊆saturatedPairs W B := sat_subset BW cap (filter_subset ..)
  have card : H.card=D.card := card_image_of_injOn ((saturated_span_injOn BW cap).mono into)
  have spec (L) (hl:L∈H) : L∈linesWithPointsFor 4 (W:Set ℝ²) ∧
      (B.filter fun p=>p∈L).card=2 ∧ (V.filter fun p=>p∈L).card=2 := by
    obtain ⟨s,sd,rfl⟩ := mem_image.mp hl
    refine ⟨saturated_four_line BW cap (into sd),?_,(mem_filter.mp sd).2⟩
    rw [show span s=affineSpan ℝ (s:Set ℝ²) by rfl,saturated_basis_points BW cap (into sd)]
    exact (mem_powersetCard.mp (mem_filter.mp sd).1).2
  refine ⟨H,?_,card ▸ active_saturated_density hη hw cap BW small dense support,spec⟩
  apply disjoint_left.mpr
  intro L hl hA
  have c := (spec L hl).2.1
  obtain ⟨p,hp⟩ := card_pos.mp (show 0<(B.filter fun p=>p∈L).card by omega)
  exact (support L hA).2.1 p (mem_filter.mp hp).1 (mem_filter.mp hp).2

#print axioms active_four_lines
end BasisCapacity
