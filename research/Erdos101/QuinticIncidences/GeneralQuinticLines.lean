import EuclideanLines
import QuinticNormalize

/-! The actual Euclidean four-point lines for an arbitrary degree-five real polynomial,
bounded by the cubic zero count on the explicitly translated abscissas. -/
noncomputable section
namespace QuinticNormalize
open EuclideanGeometry QuinticCount Polynomial

private theorem graph_lines_image (A : Finset ℝ) (P : ℝ → ℝ) {k : ℕ} (hk : 2 ≤ k)
    (B : Finset (ℝ × ℝ)) (membership : ∀ {l}, l ∈ B ↔ (onLine A P l).card = k) :
    linesWithPointsFor k (graphSet A P) = slopeLine '' (B : Set (ℝ × ℝ)) := by
  ext L
  constructor
  · rintro ⟨⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,ne,rfl⟩,card⟩
    have xy : x ≠ y := fun e => ne (congrArg _ e)
    let m := (P y-P x)/(y-x)
    let l : ℝ × ℝ := (m,P x-m*x)
    have one : P x=l.1*x+l.2 := by dsimp [l]; ring
    have two : P y=l.1*y+l.2 := by
      dsimp [l,m]
      field_simp [sub_ne_zero.mpr xy.symm]
      ring
    have eq : line[ℝ,graphPoint P x,graphPoint P y] = slopeLine l :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne ((mem_slopeLine ..).mpr one)
        ((mem_slopeLine ..).mpr two) ne
    refine ⟨l,(membership).mpr ?_,eq.symm⟩
    change ((line[ℝ, graphPoint P x, graphPoint P y] : Set ℝ²) ∩ graphSet A P).ncard=k at card
    rwa [eq,slope_intersection_card] at card
  · rintro ⟨l,hl,rfl⟩
    have card : (onLine A P l).card = k := (membership).mp hl
    obtain ⟨x,hx,y,hy,xy⟩ := Finset.one_lt_card.mp (show 1 < (onLine A P l).card by omega)
    obtain ⟨hx,one⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,two⟩ := Finset.mem_filter.mp hy
    have ne := (graphPoint_injective P).ne xy
    refine ⟨⟨graphPoint P x,⟨x,hx,rfl⟩,graphPoint P y,⟨y,hy,rfl⟩,ne,?_⟩,?_⟩
    · exact affineSpan_pair_eq_of_mem_of_mem_of_ne ((mem_slopeLine ..).mpr one)
        ((mem_slopeLine ..).mpr two) ne
    · exact (slope_intersection_card A P l).trans card


theorem euclidean_count (P : ℝ[X]) (A : Finset ℝ) {k : ℕ} (hk : 2 ≤ k) :
    (linesWithPointsFor k (graphSet A P.eval)).ncard = (originalLinesOfSize P A k).card := by
  rw [graph_lines_image A P.eval hk (originalLinesOfSize P A k) (fun {_} => mem_originalLinesOfSize hk),
    Set.ncard_image_of_injective _ slopeLine_injective, Set.ncard_coe_finset]

theorem euclidean_weighted_count {P : ℝ[X]} (hd : P.natDegree=5) (A : Finset ℝ) :
    24*(linesWithPointsFor 4 (graphSet A P.eval)).ncard +
    60*(linesWithPointsFor 5 (graphSet A P.eval)).ncard ≤
      (zeros (A.map (abscissa P).toEmbedding) (u P) (v P)).card := by
  rw [euclidean_count P A (by decide : 2 ≤ 4), euclidean_count P A (by decide : 2 ≤ 5)]
  exact QuinticNormalize.weighted_count hd A

theorem euclidean_four_lines_bound {P : ℝ[X]} (hd : P.natDegree=5) (A : Finset ℝ) {M : ℝ}
    (bound : ((zeros (A.map (abscissa P).toEmbedding) (u P) (v P)).card : ℝ) ≤ M) :
    ((linesWithPointsFor 4 (graphSet A P.eval)).ncard : ℝ) ≤ M/24 := by
  have counts := euclidean_weighted_count hd A
  have four : 24*(linesWithPointsFor 4 (graphSet A P.eval)).ncard ≤
      (zeros (A.map (abscissa P).toEmbedding) (u P) (v P)).card := by omega
  have fourReal : (24:ℝ)*(linesWithPointsFor 4 (graphSet A P.eval)).ncard ≤
      (zeros (A.map (abscissa P).toEmbedding) (u P) (v P)).card := by exact_mod_cast four
  linarith

#print axioms euclidean_four_lines_bound
end QuinticNormalize
