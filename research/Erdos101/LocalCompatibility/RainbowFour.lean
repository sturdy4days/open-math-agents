import FourWords
import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2
import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3

/-!
# Four-point lines meeting every color

For an arbitrary finite family of four-point carriers, at least four ninths
of the carriers meet all three classes of one coloring of the point set.
The 36 surjective color words are counted separately before averaging.
DPS0340's PR #42337 supplies the earlier fixed-three-role counting argument.
The registered line and disjointness criteria are from PRs #40837 and #42123.
-/
namespace MarkedLines

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical Finset
open OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3
open OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2

theorem rainbow_four (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ f : S → Fin 3, ∃ G ⊆ A, 4 * A.card ≤ 9 * G.card ∧
      ∀ L ∈ G, ∀ i : Fin 3, ∃ p : S, p.1 ∈ L ∧ f p = i := by
  let good (L : AffineSubspace ℝ ℝ²) (f : S → Fin 3) :=
    ∀ i : Fin 3, ∃ p : S, p.1 ∈ L ∧ f p = i
  have count (L) (hL : L ∈ A) : 4 * Fintype.card (S → Fin 3) ≤
      9 * (Finset.univ.filter (good L)).card := by
    let P := S.filter (fun p => p ∈ L)
    have hP : P.card = 4 := four_points (hA L hL)
    have sub : P ⊆ S := Finset.filter_subset _ _
    let e : Fin 4 ≃ P := (Fintype.equivOfCardEq (by
      rw [Fintype.card_coe, hP, Fintype.card_fin])).symm
    let Word := {g : Fin 4 → Fin 3 // ∀ i, ∃ j, g j = i}
    let Tail := ↥(S \ P) → Fin 3
    let extend (a : Word × Tail) (x : S) : Fin 3 :=
      if hx : (x : ℝ²) ∈ P then a.1.val (e.symm ⟨x,hx⟩)
      else a.2 ⟨x,Finset.mem_sdiff.mpr ⟨x.2,hx⟩⟩
    have marked (a : Word × Tail) (j : Fin 4) :
        extend a ⟨e j, sub (e j).2⟩ = a.1.val j := by
      simp [extend,(e j).2]
    have inj : Function.Injective extend := by
      intro a b eq
      apply Prod.ext
      · apply Subtype.ext
        funext j
        exact (marked a j).symm.trans ((congr_fun eq ⟨e j,sub (e j).2⟩).trans (marked b j))
      · funext p
        obtain ⟨hp, hP⟩ := Finset.mem_sdiff.mp p.2
        simpa only [extend,dif_neg hP] using congr_fun eq ⟨p.1,hp⟩
    have image : Finset.univ.image extend ⊆ Finset.univ.filter (good L) := by
      intro f hf
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hf
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      intro i
      obtain ⟨j,hj⟩ := a.1.2 i
      exact ⟨⟨e j,sub (e j).2⟩,(Finset.mem_filter.mp (e j).2).2,(marked a j).trans hj⟩
    have hle := Finset.card_le_card image
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ, Fintype.card_prod,
      show Fintype.card Word = 36 from surjective_word_count] at hle
    have hadd : (S \ P).card + 4 = S.card := by
      rw [← hP]
      exact Finset.card_sdiff_add_card_eq_card sub
    have total : Fintype.card (S → Fin 3) = 81 * Fintype.card Tail := by
      simp only [Tail, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      rw [← hadd,pow_add]
      ring
    omega
  have total : ∑ _L ∈ A, 4 * Fintype.card (S → Fin 3) ≤
      9 * ∑ f : S → Fin 3, (A.filter fun L => good L f).card := by
    calc
      _ ≤ ∑ L ∈ A, 9 * (Finset.univ.filter (good L)).card := Finset.sum_le_sum count
      _ = _ := by
        rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow good
  by_contra h
  have strict (f : S → Fin 3) : 9 * (A.filter fun L => good L f).card < 4*A.card := by
    by_contra! hle
    exact h ⟨f,_,Finset.filter_subset _ _,hle,fun L hL => (Finset.mem_filter.mp hL).2⟩
  have lt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (S → Fin 3)))
    Finset.univ_nonempty (fun f _ => strict f)
  rw [Finset.mul_sum] at total
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at lt total
  nlinarith only [lt,total]

theorem rainbow_triples (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ f : S → Fin 3, ∃ T : Finset (S × S × S), 4 * A.card ≤ 9 * T.card ∧
      ExplicitDisjoint T ∧
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]) ∧
      ∀ e ∈ T, f e.1 = 0 ∧ f e.2.1 = 1 ∧ f e.2.2 = 2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ A ∧
        (e.2.2 : ℝ²) ∈ line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] := by
  obtain ⟨f,G,hG,card,hit⟩ := rainbow_four S A hA
  let v (L : G) (i : Fin 3) := (hit L L.2 i).choose
  have hv (L : G) (i : Fin 3) : (v L i : ℝ²) ∈ L.1 ∧ f (v L i) = i :=
    (hit L L.2 i).choose_spec
  let edge (L : G) : S × S × S := (v L 0,v L 1,v L 2)
  let carrier (e : S × S × S) := line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]
  have line_eq (L : G) : carrier (edge L) = L.1 := by
    apply line_through (hA L (hG L.2)) (hv L 0).1 (hv L 1).1
    intro eq
    have neq := (hv L 0).2.symm.trans ((congrArg f (Subtype.ext eq)).trans (hv L 1).2)
    exact (by decide : (0 : Fin 3) ≠ 1) neq
  have inj : Function.Injective edge := by
    intro a b eq
    exact Subtype.ext ((line_eq a).symm.trans ((congrArg carrier eq).trans (line_eq b)))
  let T := G.attach.image edge
  have size : T.card = G.card := by
    rw [Finset.card_image_of_injective _ inj, Finset.card_attach]
  have cInj : (T : Set (S × S × S)).InjOn carrier := by
    intro e he e' he' eq
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp he'
    have h : a = b := Subtype.ext ((line_eq a).symm.trans (eq.trans (line_eq b)))
    exact congrArg edge h
  have prop (e) (he : e ∈ T) : f e.1 = 0 ∧ f e.2.1 = 1 ∧ f e.2.2 = 2 ∧
      carrier e ∈ A ∧ (e.2.2 : ℝ²) ∈ carrier e := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
    rw [line_eq]
    exact ⟨(hv a 0).2,(hv a 1).2,(hv a 2).2,hG a.2,(hv a 2).1⟩
  refine ⟨f,T,size.symm ▸ card,explicitDisjoint_of_injOn_line cInj ?_,cInj,prop⟩
  intro e he
  obtain ⟨h0,h1,h2,_,hcol⟩ := prop e he
  refine ⟨?_,?_,?_,hcol⟩
  · exact fun eq => (by decide : (0 : Fin 3) ≠ 1) (h0.symm.trans ((congrArg f eq).trans h1))
  · exact fun eq => (by decide : (0 : Fin 3) ≠ 2) (h0.symm.trans ((congrArg f eq).trans h2))
  · exact fun eq => (by decide : (1 : Fin 3) ≠ 2) (h1.symm.trans ((congrArg f eq).trans h2))

#print axioms rainbow_four
#print axioms rainbow_triples
end MarkedLines
