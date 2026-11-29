import RainbowFour

/-!
# Color-separated triples with interior affine parameter

Exactly 18 of the 81 colorings of four ordered points admit a triple whose
third color is strictly between the other two colors. This yields at least
two ninths of a prescribed family with all parameters in the open unit
interval. The parameters equal the ratios of projected coordinate differences.
-/
namespace MarkedLines
open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical Finset
open OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3
open OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2

/-- The third argument lies strictly between the first two. -/
abbrev interior {α : Type*} [LT α] (x y z : α) : Prop :=
  (x < z ∧ z < y) ∨ (y < z ∧ z < x)

private abbrev Word := {g : Fin 4 → Fin 3 // ∃ i j k, g i = 0 ∧ g j = 1 ∧
    g k = 2 ∧ interior i j k}

private theorem word_count : Fintype.card Word = 18 := by decide +kernel

private theorem ordered_chart (P : Finset ℝ²) (sz : P.card = 4)
    (inj : (P : Set ℝ²).InjOn (fun p => p 0)) :
    ∃ e : Fin 4 ≃ P, StrictMono (fun i => (e i : ℝ²) 0) := by
  let Q := P.image (fun p => p 0)
  have hQ : Q.card = 4 := (Finset.card_image_of_injOn inj).trans sz
  let x (p : P) : Q := ⟨p.val 0,Finset.mem_image.mpr ⟨p,p.2,rfl⟩⟩
  have bij : Function.Bijective x := by
    constructor
    · intro a b eq
      exact Subtype.ext (inj a.2 b.2 (congrArg Subtype.val eq))
    · intro q
      obtain ⟨p,hp,heq⟩ := Finset.mem_image.mp q.2
      exact ⟨⟨p,hp⟩,Subtype.ext heq⟩
  let coord := Equiv.ofBijective x bij
  let order := Q.orderIsoOfFin hQ
  refine ⟨order.toEquiv.trans coord.symm,?_⟩
  have val (a : Fin 4) : ((coord.symm (order a) : P) : ℝ²) 0 = (order a : ℝ) :=
    congrArg Subtype.val (coord.apply_symm_apply _)
  intro i j hij
  change ((coord.symm (order i) : P) : ℝ²) 0 < ((coord.symm (order j) : P) : ℝ²) 0
  rw [val i,val j]
  exact order.strictMono hij

private theorem affine_interior {x y z : ℝ²} {t : ℝ}
    (hz : z = (1-t) • x + t • y) (mid : interior (x 0) (y 0) (z 0)) :
    t = (z 0 - x 0) / (y 0 - x 0) ∧ 0 < t ∧ t < 1 := by
  have eq : z 0 = (1-t) * x 0 + t * y 0 := by
    simpa using congrArg (fun p : ℝ² => p 0) hz
  have den : y 0 - x 0 ≠ 0 := by
    rcases mid with ⟨h,k⟩ | ⟨h,k⟩ <;> linarith
  have formula : t = (z 0 - x 0) / (y 0 - x 0) := (eq_div_iff den).mpr (by linarith)
  refine ⟨formula,?_⟩
  rw [formula]
  rcases mid with ⟨h,k⟩ | ⟨h,k⟩
  · have hden : 0 < y 0 - x 0 := by linarith
    exact ⟨div_pos (by linarith) hden,(div_lt_one hden).mpr (by linarith)⟩
  · have hden : y 0 - x 0 < 0 := by linarith
    exact ⟨div_pos_of_neg_of_neg (by linarith) hden,
      (div_lt_iff_of_neg hden).mpr (by linarith)⟩

private abbrev Good (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) (f : S → Fin 3) :=
  ∃ x y z : S, x.val ∈ L ∧ y.val ∈ L ∧ z.val ∈ L ∧
    f x = 0 ∧ f y = 1 ∧ f z = 2 ∧ interior (x.val 0) (y.val 0) (z.val 0)

theorem interior_carriers (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (nv : ∀ L ∈ A, ¬ ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0) :
    ∃ f : S → Fin 3, ∃ G ⊆ A, 2*A.card ≤ 9*G.card ∧ ∀ L ∈ G, Good S L f := by
  have count (L) (hL : L ∈ A) : 2*Fintype.card (S → Fin 3) ≤
      9*(Finset.univ.filter (Good S L)).card := by
    let P := S.filter (fun p => p ∈ L)
    have hP : P.card = 4 := four_points (hA L hL)
    have sub : P ⊆ S := Finset.filter_subset _ _
    obtain ⟨e,order⟩ := ordered_chart P hP (by
      intro a ha b hb eq
      obtain ⟨aS,aL⟩ := Finset.mem_filter.mp ha
      obtain ⟨bS,bL⟩ := Finset.mem_filter.mp hb
      by_contra ne
      exact nv L hL ⟨a,aS,b,bS,aL,bL,ne,eq⟩)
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
    have image : Finset.univ.image extend ⊆ Finset.univ.filter (Good S L) := by
      intro f hf
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hf
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      obtain ⟨i,j,k,hi,hj,hk,mid⟩ := a.1.2
      refine ⟨⟨e i,sub (e i).2⟩,⟨e j,sub (e j).2⟩,⟨e k,sub (e k).2⟩,
        (Finset.mem_filter.mp (e i).2).2,(Finset.mem_filter.mp (e j).2).2,
        (Finset.mem_filter.mp (e k).2).2,(marked a i).trans hi,(marked a j).trans hj,
        (marked a k).trans hk,?_⟩
      rcases mid with ⟨ik,kj⟩ | ⟨jk,ki⟩
      · exact Or.inl ⟨order ik,order kj⟩
      · exact Or.inr ⟨order jk,order ki⟩
    have hle := Finset.card_le_card image
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ, Fintype.card_prod,
      word_count] at hle
    have hadd : (S \ P).card + 4 = S.card := by
      rw [← hP]
      exact Finset.card_sdiff_add_card_eq_card sub
    have total : Fintype.card (S → Fin 3) = 81 * Fintype.card Tail := by
      simp only [Tail, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      rw [← hadd,pow_add]
      ring
    omega
  have total : ∑ _L ∈ A, 2 * Fintype.card (S → Fin 3) ≤
      9 * ∑ f : S → Fin 3, (A.filter fun L => Good S L f).card := by
    calc
      _ ≤ ∑ L ∈ A, 9 * (Finset.univ.filter (Good S L)).card := Finset.sum_le_sum count
      _ = _ := by
        rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (Good S)
  by_contra h
  have strict (f : S → Fin 3) : 9 * (A.filter fun L => Good S L f).card < 2*A.card := by
    by_contra! hle
    exact h ⟨f,_,Finset.filter_subset _ _,hle,fun L hL => (Finset.mem_filter.mp hL).2⟩
  have lt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (S → Fin 3)))
    Finset.univ_nonempty (fun f _ => strict f)
  rw [Finset.mul_sum] at total
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at lt total
  nlinarith only [lt,total]

theorem interior_triples (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (nv : ∀ L ∈ A, ¬ ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0) :
    ∃ f : S → Fin 3, ∃ T : Finset (S × S × S), 2 * A.card ≤ 9 * T.card ∧
      ExplicitDisjoint T ∧
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]) ∧
      ∀ e ∈ T, f e.1 = 0 ∧ f e.2.1 = 1 ∧ f e.2.2 = 2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ A ∧
        let x : ℝ² := e.1; let y : ℝ² := e.2.1; let z : ℝ² := e.2.2
        let t := (z 0 - x 0) / (y 0 - x 0)
        0 < t ∧ t < 1 ∧ z = (1-t) • x + t • y := by
  obtain ⟨f,G,hG,card,hit⟩ := interior_carriers S A hA nv
  choose x y z hx hy hz fx fy fz mid using fun L : G => hit L L.2
  let edge (L : G) : S × S × S := (x L,y L,z L)
  let carrier (e : S × S × S) := line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]
  have line_eq (L : G) : carrier (edge L) = L.1 := by
    refine line_through (hA L (hG L.2)) (hx L) (hy L) (fun eq => ?_)
    exact (by decide : (0 : Fin 3) ≠ 1) ((fx L).symm.trans ((congrArg f (Subtype.ext eq)).trans (fy L)))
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
      carrier e ∈ A ∧ (e.2.2 : ℝ²) ∈ carrier e ∧
      interior (e.1.val 0) (e.2.1.val 0) (e.2.2.val 0) := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
    rw [line_eq]
    exact ⟨fx a,fy a,fz a,hG a.2,hz a,mid a⟩
  have dist (e) (he : e ∈ T) : e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      (e.2.2 : ℝ²) ∈ carrier e := by
    obtain ⟨h0,h1,h2,_,hcol,_⟩ := prop e he
    refine ⟨?_,?_,?_,hcol⟩
    · exact fun eq => (by decide : (0 : Fin 3) ≠ 1) (h0.symm.trans ((congrArg f eq).trans h1))
    · exact fun eq => (by decide : (0 : Fin 3) ≠ 2) (h0.symm.trans ((congrArg f eq).trans h2))
    · exact fun eq => (by decide : (1 : Fin 3) ≠ 2) (h1.symm.trans ((congrArg f eq).trans h2))
  refine ⟨f,T,size.symm ▸ card,explicitDisjoint_of_injOn_line cInj dist,cInj,?_⟩
  intro e he
  obtain ⟨a,b,c,ha,_,middle⟩ := prop e he
  obtain ⟨d₁,d₂,d₃,col⟩ := dist e he
  obtain ⟨t,⟨ht,_,_⟩,_⟩ := exists_unique_affine_ratio (Subtype.coe_ne_coe.mpr d₁)
    (Subtype.coe_ne_coe.mpr d₂) (Subtype.coe_ne_coe.mpr d₃) col
  obtain ⟨formula,hpos,hlt⟩ := affine_interior ht middle
  exact ⟨a,b,c,ha,formula ▸ hpos,formula ▸ hlt,formula ▸ ht⟩

#print axioms interior_triples
end MarkedLines
