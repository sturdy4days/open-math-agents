import Mathlib

noncomputable section
open Finset BigOperators
namespace QuinticCount

def graph (u v x : ℝ) : ℝ := x^5 + u*x^3 + v*x^2

def cubic (u v x y z : ℝ) : ℝ :=
  x^3 + y^3 + z^3 + x^2*y + x^2*z + y^2*x + y^2*z + z^2*x + z^2*y +
  x*y*z + u*(x+y+z) + v

theorem triple_zero {u v m b x y z : ℝ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : graph u v x = m*x+b) (hy : graph u v y = m*y+b) (hz : graph u v z = m*z+b) :
    cubic u v x y z = 0 := by
  have zero : (x-y)*(x-z)*(y-z)*cubic u v x y z = 0 := by
    calc
      _ = (y-z)*graph u v x + (z-x)*graph u v y + (x-y)*graph u v z := by
        unfold graph cubic
        ring
      _ = 0 := by rw [hx,hy,hz]; ring
  exact (mul_eq_zero.mp zero).resolve_left
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hxz)) (sub_ne_zero.mpr hyz))

def onLine (A : Finset ℝ) (P : ℝ → ℝ) (l : ℝ × ℝ) : Finset ℝ :=
  A.filter fun x => P x = l.1*x + l.2

def zeros (A : Finset ℝ) (u v : ℝ) : Finset (Fin 3 → A) :=
  Finset.univ.filter fun t => cubic u v (t 0) (t 1) (t 2) = 0

theorem line_unique {P : ℝ → ℝ} {l k : ℝ × ℝ} {x y : ℝ} (hne : x ≠ y)
    (h₁ : P x = l.1*x+l.2) (h₂ : P y = l.1*y+l.2)
    (h₃ : P x = k.1*x+k.2) (h₄ : P y = k.1*y+k.2) : l=k := by
  have h : (l.1-k.1)*(x-y) = 0 := by
    linear_combination -h₁ + h₂ + h₃ - h₄
  have first : l.1 = k.1 := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne))
  apply Prod.ext first
  rw [first] at h₁
  linarith

theorem triple_count (A : Finset ℝ) (u v : ℝ) (L : Finset (ℝ × ℝ)) :
    ∑ l ∈ L, (onLine A (graph u v) l).card.descFactorial 3 ≤ (zeros A u v).card := by
  classical
  let B := fun l : ℝ×ℝ => onLine A (graph u v) l
  let get {l : L} (f : Fin 3 ↪ ↥(B l)) (i : Fin 3) : A :=
    ⟨(f i).val,(Finset.mem_filter.mp (f i).property).1⟩
  have on {l : L} (f : Fin 3 ↪ ↥(B l)) (i : Fin 3) :
      graph u v (get f i) = l.val.1*(get f i : ℝ) + l.val.2 :=
    (Finset.mem_filter.mp (f i).property).2
  have diff {l : L} (f : Fin 3 ↪ ↥(B l)) {i j : Fin 3} (h : i ≠ j) :
      (get f i : ℝ) ≠ (get f j : ℝ) := fun he => h (f.injective (Subtype.ext he))
  let embed (w : Σ l : L, Fin 3 ↪ ↥(B l)) : ↥(zeros A u v) :=
    ⟨get w.2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,triple_zero
      (diff w.2 (by decide : (0 : Fin 3) ≠ 1)) (diff w.2 (by decide : (0 : Fin 3) ≠ 2))
      (diff w.2 (by decide : (1 : Fin 3) ≠ 2)) (on w.2 0) (on w.2 1) (on w.2 2)⟩⟩
  have inject : Function.Injective embed := by
    rintro ⟨l,f⟩ ⟨k,g⟩ eq
    have coord (i : Fin 3) : (get f i : ℝ) = (get g i : ℝ) :=
      congrArg (fun w : ↥(zeros A u v) => (w.val i : ℝ)) eq
    have lk : l = k := by
      apply Subtype.ext
      exact line_unique (diff f (by decide : (0:Fin 3) ≠ 1)) (on f 0) (on f 1)
        (by rw [coord];exact on g 0) (by rw [coord];exact on g 1)
    subst k
    have fg : f=g := Function.Embedding.ext fun i => Subtype.ext (coord i)
    subst g
    rfl
  have bound := Fintype.card_le_of_injective embed inject
  rw [← Finset.sum_attach L (fun l => (onLine A (graph u v) l).card.descFactorial 3)]
  simpa [Fintype.card_sigma,Fintype.card_embedding_eq,B] using bound

#print axioms triple_count

open Polynomial in
theorem at_most_five (A : Finset ℝ) (u v : ℝ) (l : ℝ × ℝ) :
    (onLine A (graph u v) l).card ≤ 5 := by
  let p : ℝ[X] := X^5 + C u*X^3 + C v*X^2 - C l.1*X - C l.2
  have deg : p.natDegree = 5 := by dsimp [p]; compute_degree!
  have nz : p ≠ 0 := by intro h; rw [h,natDegree_zero] at deg; omega
  rw [← deg]
  apply card_le_degree_of_subset_roots
  intro x hx
  apply (mem_roots nz).mpr
  have h := (Finset.mem_filter.mp (show x ∈ onLine A (graph u v) l from hx)).2
  change p.eval x = 0
  simp [p]
  unfold graph at h
  linarith

def secants (A : Finset ℝ) (P : ℝ → ℝ) : Finset (ℝ × ℝ) :=
  (A ×ˢ A).image fun xy =>
    let m := (P xy.1 - P xy.2)/(xy.1 - xy.2)
    (m,P xy.1-m*xy.1)

theorem mem_secants {A : Finset ℝ} {P : ℝ → ℝ} {l : ℝ × ℝ}
    (h : 2 ≤ (onLine A P l).card) : l ∈ secants A P := by
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp h
  obtain ⟨hAx,hx'⟩ := Finset.mem_filter.mp hx
  obtain ⟨hAy,hy'⟩ := Finset.mem_filter.mp hy
  refine Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hAx,hAy⟩,?_⟩
  have slope : (P x-P y)/(x-y) = l.1 := by
    apply (div_eq_iff (sub_ne_zero.mpr hxy)).2
    rw [hx',hy'];ring
  apply Prod.ext
  · exact slope
  · change P x-(P x-P y)/(x-y)*x=l.2
    rw [slope,hx']; ring

def linesOfSize (A : Finset ℝ) (u v : ℝ) (k : ℕ) : Finset (ℝ × ℝ) :=
  (secants A (graph u v)).filter fun l => (onLine A (graph u v) l).card = k

theorem mem_linesOfSize {A : Finset ℝ} {u v : ℝ} {l : ℝ × ℝ} {k : ℕ} (hk : 2 ≤ k) :
    l ∈ linesOfSize A u v k ↔ (onLine A (graph u v) l).card = k := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · exact fun h => Finset.mem_filter.mpr ⟨mem_secants (h.symm ▸ hk),h⟩

theorem weighted_count (A : Finset ℝ) (u v : ℝ) :
    24*(linesOfSize A u v 4).card + 60*(linesOfSize A u v 5).card ≤ (zeros A u v).card := by
  classical
  let L := linesOfSize A u v
  let weight := fun l => (onLine A (graph u v) l).card.descFactorial 3
  have sum (k : ℕ) (hk : 2 ≤ k) :
      ∑ l ∈ L k, weight l = k.descFactorial 3 * (L k).card := by
    calc
      _ = ∑ _l ∈ L k, k.descFactorial 3 := Finset.sum_congr rfl fun l hl => by
        dsimp [weight]
        rw [(mem_linesOfSize hk).mp hl]
      _ = _ := by simp [Nat.mul_comm]
  have disjoint : Disjoint (L 4) (L 5) := by
    apply Finset.disjoint_left.mpr
    intro l h4 h5
    have a := (mem_linesOfSize (by decide : 2 ≤ 4)).mp h4
    have b := (mem_linesOfSize (by decide : 2 ≤ 5)).mp h5
    omega
  have h : ∑ l ∈ L 4 ∪ L 5, weight l ≤ (zeros A u v).card := triple_count A u v _
  rw [Finset.sum_union disjoint,sum 4 (by decide),sum 5 (by decide)] at h
  exact h

theorem quadruple_count (A : Finset ℝ) (u v : ℝ) :
    12*((linesOfSize A u v 4).card + 5*(linesOfSize A u v 5).card) ≤ (zeros A u v).card := by
  have := weighted_count A u v
  omega

#print axioms at_most_five
#print axioms weighted_count
#print axioms quadruple_count

def quadruples (A : Finset ℝ) (u v : ℝ) : Finset (Finset ℝ) :=
  (linesOfSize A u v 4 ∪ linesOfSize A u v 5).biUnion
    fun l => (onLine A (graph u v) l).powersetCard 4

theorem mem_quadruples {A U : Finset ℝ} {u v : ℝ} :
    U ∈ quadruples A u v ↔ U.card = 4 ∧ ∃ l, U ⊆ onLine A (graph u v) l := by
  constructor
  · intro h
    obtain ⟨l,_,hu⟩ := Finset.mem_biUnion.mp h
    exact ⟨(Finset.mem_powersetCard.mp hu).2,l,(Finset.mem_powersetCard.mp hu).1⟩
  · rintro ⟨h4,l,hs⟩
    have lo := Finset.card_le_card hs
    have hi := at_most_five A u v l
    have mem : l ∈ linesOfSize A u v 4 ∪ linesOfSize A u v 5 := by
      rw [Finset.mem_union,mem_linesOfSize (by decide),mem_linesOfSize (by decide)]
      omega
    exact Finset.mem_biUnion.mpr ⟨l,mem,Finset.mem_powersetCard.mpr ⟨hs,h4⟩⟩

theorem quadruples_card (A : Finset ℝ) (u v : ℝ) :
    (quadruples A u v).card = (linesOfSize A u v 4).card + 5*(linesOfSize A u v 5).card := by
  classical
  let L := linesOfSize A u v
  let P := graph u v
  have disjoint : Disjoint (L 4) (L 5) := by
    apply Finset.disjoint_left.mpr
    intro l h4 h5
    have h := (mem_linesOfSize (by decide : 2 ≤ 4)).mp h4
    have h' := (mem_linesOfSize (by decide : 2 ≤ 5)).mp h5
    omega
  have separate : (↑(L 4 ∪ L 5) : Set (ℝ × ℝ)).PairwiseDisjoint
      (fun l => (onLine A P l).powersetCard 4) := by
    intro l _ k _ ne
    apply Finset.disjoint_left.mpr
    intro U hl hk
    obtain ⟨sl,size⟩ := Finset.mem_powersetCard.mp hl
    obtain ⟨sk,_⟩ := Finset.mem_powersetCard.mp hk
    obtain ⟨x,hx,y,hy,xy⟩ := Finset.one_lt_card.mp (show 1 < U.card by omega)
    exact ne (line_unique xy (Finset.mem_filter.mp (sl hx)).2 (Finset.mem_filter.mp (sl hy)).2
      (Finset.mem_filter.mp (sk hx)).2 (Finset.mem_filter.mp (sk hy)).2)
  have sum (k : ℕ) (hk : 2 ≤ k) :
      ∑ l ∈ L k, ((onLine A P l).powersetCard 4).card = k.choose 4 * (L k).card := by
    calc
      _ = ∑ _l ∈ L k, k.choose 4 := Finset.sum_congr rfl fun l hl => by
        rw [Finset.card_powersetCard,(mem_linesOfSize hk).mp hl]
      _ = _ := by simp [Nat.mul_comm]
  change ((L 4 ∪ L 5).biUnion fun l => (onLine A P l).powersetCard 4).card = _
  rw [Finset.card_biUnion separate,Finset.sum_union disjoint,sum 4 (by decide),sum 5 (by decide)]
  change 1*(L 4).card+5*(L 5).card = _
  rw [one_mul]

theorem quadruples_bound (A : Finset ℝ) (u v : ℝ) :
    12*(quadruples A u v).card ≤ (zeros A u v).card := by
  rw [quadruples_card]
  exact quadruple_count A u v

theorem four_lines_bound {A : Finset ℝ} {u v M : ℝ} (bound : ((zeros A u v).card : ℝ) ≤ M) :
    ((linesOfSize A u v 4).card : ℝ) ≤ M/24 := by
  have h := weighted_count A u v
  have have4 : 24*(linesOfSize A u v 4).card ≤ (zeros A u v).card := by omega
  have hR : (24:ℝ)*(linesOfSize A u v 4).card ≤ (zeros A u v).card := by exact_mod_cast have4
  linarith

#print axioms quadruples_bound
#print axioms four_lines_bound
end QuinticCount
