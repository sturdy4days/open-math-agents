import Mathlib
import research.Erdos142.Thinning
import FormalConjectures.ErdosProblems.«142»

/-! # Obstructions created by deleting arbitrary sites

Use one-based ranks so that the compressed set lives in the very interval
used by the registered Erdős #142 extremal function.
-/
namespace APCompression

open Finset RothThinning
open scoped Classical

def position (S : Finset ℕ) (x : ℕ) := rank S x + 1

noncomputable def patterns (k : ℕ) (A S : Finset ℕ) :=
  (A ∩ S).powerset.filter fun T =>
    ((T.image (position S) : Finset ℕ) : Set ℕ).IsAPOfLength k

def leader (T : Finset ℕ) := if h : T.Nonempty then T.min' h else 0

/-- Every set of sites meeting all compressed progressions costs at least the
excess over the registered extremum, even if the input contains progressions. -/
theorem transversal_bound {k : ℕ} (A S C : Finset ℕ)
    (hit : ∀ T ∈ patterns k A S, ∃ x ∈ T, x ∈ C) :
    (A ∩ S).card ≤ Erdos142.r k S.card + C.card := by
  classical
  let U := A ∩ S
  let B := U \ C
  have inS {x : ℕ} (hx : x ∈ B) : x ∈ S := (mem_inter.mp (mem_sdiff.mp hx).1).2
  have inj : Set.InjOn (position S) (B : Set ℕ) := by
    intro x hx y hy eq
    change rank S x + 1 = rank S y + 1 at eq
    rcases lt_trichotomy x y with h|h|h
    · have := strict_rank (inS hx) h
      omega
    · exact h
    · have := strict_rank (inS hy) h
      omega
  have bound : B.card ≤ Erdos142.r k S.card := by
    rw [←card_image_of_injOn inj]
    apply le_csSup
    · refine ⟨(Icc 1 S.card).card,?_⟩
      rintro n ⟨D,ds,_,rfl⟩
      exact card_le_card ds
    refine ⟨B.image (position S),?_,?_,rfl⟩
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      have := rank_lt (inS hx)
      apply mem_Icc.mpr
      unfold position
      omega
    intro V hV hAP
    let D := B.filter fun x => position S x ∈ V
    have im : ((D.image (position S) : Finset ℕ) : Set ℕ) = V := by
      ext y
      constructor
      · intro hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        exact (mem_filter.mp hx).2
      · intro hy
        obtain ⟨x,hx,ex⟩ := mem_image.mp (hV hy)
        exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,ex ▸ hy⟩,ex⟩
    have hD : D ∈ patterns k A S := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (fun x hx => (mem_sdiff.mp (mem_filter.mp hx).1).1),?_⟩
      rw [im]
      exact hAP
    obtain ⟨x,hx,hC⟩ := hit D hD
    exact False.elim ((mem_sdiff.mp (mem_filter.mp hx).1).2 hC)
  have cover : U ⊆ B ∪ C := by
    intro x hx
    by_cases h : x ∈ C
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_right bound _))

/-- One distinguishes the least retained point of each progression. -/
theorem witnesses_required {k : ℕ} (hk : 0 < k) (A S : Finset ℕ) :
    (A ∩ S).card ≤ Erdos142.r k S.card + ((patterns k A S).image leader).card := by
  classical
  apply transversal_bound
  intro T hT
  obtain ⟨a,d,_,rows⟩ := (mem_filter.mp hT).2
  have ha : a ∈ ((T.image (position S) : Finset ℕ) : Set ℕ) := by
    rw [rows]
    exact ⟨0,by exact_mod_cast hk,by simp⟩
  obtain ⟨x,hx,_⟩ := mem_image.mp ha
  have ne : T.Nonempty := ⟨x,hx⟩
  exact ⟨leader T,by simp [leader,ne,min'_mem],mem_image.mpr ⟨T,hT,rfl⟩⟩

/-- Double counting the retained input points gives a size-conditioned
inequality for every progression length and every interval mask size. -/
theorem averaged {k : ℕ} (hk : 0 < k) {A U : Finset ℕ} (sub : A ⊆ U) (m : ℕ) :
    A.card * (U.card-1).choose m ≤
    U.card.choose (m+1) * Erdos142.r k (m+1) +
      ∑ S ∈ U.powersetCard (m+1), ((patterns k A S).image leader).card := by
  classical
  let masks := U.powersetCard (m+1)
  have pointwise : ∀ S ∈ masks, (A.filter fun x => x ∈ S).card ≤
      Erdos142.r k (m+1) + ((patterns k A S).image leader).card := by
    intro S hS
    have eq : (A.filter fun x => x ∈ S) = A ∩ S := by ext; simp
    rw [eq,←(mem_powersetCard.mp hS).2]
    exact witnesses_required hk A S
  have all := sum_le_sum pointwise
  have count : (∑ S ∈ masks, (A.filter fun x => x ∈ S).card) =
      A.card * (U.card-1).choose m := by
    calc
      _ = ∑ x ∈ A,(masks.filter fun S => x ∈ S).card := by
        simp only [card_filter]
        exact sum_comm
      _ = ∑ _ ∈ A, (U.card-1).choose m :=
        sum_congr rfl (fun x hx => masks_through_point (sub hx) m)
      _ = _ := by simp
  rw [count,sum_add_distrib] at all
  simpa [masks] using all

/-- A prospective 69-point set on 117 sites needs at least 5568 distinct
(mask, least point) pairs after two deletions, using the published r₅(115)=67. -/
theorem five_at_117 {A : Finset ℕ} (ha : A ⊆ range 117) (size : A.card = 69)
    (h115 : Erdos142.r 5 115 ≤ 67) :
    5568 ≤ ∑ S ∈ (range 117).powersetCard 115, ((patterns 5 A S).image leader).card := by
  have h := averaged (k:=5) (by decide) ha 114
  rw [size,card_range] at h
  norm_num [Nat.choose] at h
  omega

/-- Deleting any two holes of a proposed 69-point example creates progressions
with empty common intersection. For every chosen site, one progression avoids it. -/
theorem no_common_site {A D : Finset ℕ} (ha : A ⊆ range 117) (hD : D ⊆ range 117)
    (sz : A.card = 69) (del : D.card = 2) (holes : Disjoint A D)
    (h115 : Erdos142.r 5 115 ≤ 67) (x : ℕ) :
    ∃ T ∈ patterns 5 A (range 117 \ D), x ∉ T := by
  classical
  by_contra! contrary
  have bound := transversal_bound (k:=5) A (range 117 \ D) {x}
    (fun T hT => ⟨x,contrary T hT,mem_singleton_self _⟩)
  have sub : A ⊆ range 117 \ D := fun y hy => mem_sdiff.mpr ⟨ha hy,disjoint_left.mp holes hy⟩
  rw [inter_eq_left.mpr sub,sz,card_sdiff_of_subset hD,card_range,del,card_singleton] at bound
  change 69 ≤ Erdos142.r 5 115 + 1 at bound
  omega

end APCompression

/- # Counting site deletions in disjoint regions -/
namespace APCompression
open Finset

/-- Fix the number of deletions in each of a collection of disjoint regions.
The resulting deletion masks are counted by a product of binomial coefficients. -/
theorem region_count {ι α : Type*} [Fintype ι] [DecidableEq α]
    (R : ι → Finset α) (c : ι → ℕ) (dis : ∀ i j, i ≠ j → Disjoint (R i) (R j)) :
    (((univ.biUnion R).powerset).filter (fun D => ∀ i, (D ∩ R i).card = c i)).card =
      ∏ i, (R i).card.choose (c i) := by
  classical
  let cut := fun (D : Finset α) i => D ∩ R i
  let glue := fun (f : ι → Finset α) => univ.biUnion f
  let choices := Fintype.piFinset fun i => (R i).powersetCard (c i)
  have recover (f : ι → Finset α) (h : f ∈ choices) : cut (glue f) = f := by
    funext i
    ext x
    constructor
    · intro hx
      obtain ⟨hu,hin⟩ := mem_inter.mp hx
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hu
      by_cases eq : i = j
      · simpa [eq] using hj
      · have hjr := (mem_powersetCard.mp (Fintype.mem_piFinset.mp h j)).1 hj
        exact False.elim (disjoint_left.mp (dis i j eq) hin hjr)
    · intro hx
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,hx⟩,
        (mem_powersetCard.mp (Fintype.mem_piFinset.mp h i)).1 hx⟩
  have bij : (((univ.biUnion R).powerset).filter (fun D => ∀ i, (D ∩ R i).card = c i)).card =
      choices.card := by
    apply card_nbij' cut glue
    · intro D h
      exact Fintype.mem_piFinset.mpr (fun i =>
        mem_powersetCard.mpr ⟨inter_subset_right,(mem_filter.mp h).2 i⟩)
    · intro f h
      apply mem_filter.mpr
      constructor
      · apply mem_powerset.mpr
        intro x hx
        obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
        exact mem_biUnion.mpr ⟨i,mem_univ _,(mem_powersetCard.mp (Fintype.mem_piFinset.mp h i)).1 hi⟩
      · intro i
        change (cut (glue f) i).card = c i
        rw [recover f h]
        exact (mem_powersetCard.mp (Fintype.mem_piFinset.mp h i)).2
    · intro D h
      ext x
      constructor
      · intro hx
        obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
        exact (mem_inter.mp hi).1
      · intro hx
        obtain ⟨i,_,hi⟩ := mem_biUnion.mp ((mem_powerset.mp (mem_filter.mp h).1) hx)
        exact mem_biUnion.mpr ⟨i,mem_univ _,mem_inter.mpr ⟨hx,hi⟩⟩
    · exact recover
  simpa [choices,Fintype.card_piFinset] using bij

end APCompression

/- # Five points under two deletions

The eligible deletion sites split into four open gaps and the exterior.
-/
namespace APCompression
open Finset RothThinning
open scoped Classical

def bands (N a b c d e : ℕ) : Fin 5 → Finset ℕ :=
  ![Ioo a b,Ioo b c,Ioo c d,Ioo d e,range N \ Icc a e]

theorem band_disjoint {N a b c d e : ℕ}
    (h₁ : a < b) (h₂ : b < c) (h₃ : c < d) (h₄ : d < e) :
    ∀ i j, i ≠ j → Disjoint (bands N a b c d e i) (bands N a b c d e j) := by
  intro i j ne
  apply disjoint_left.mpr
  intro x hx hy
  fin_cases i <;> fin_cases j <;> simp_all [bands] <;> omega

theorem union_bands {N a b c d e : ℕ}
    (h₁ : a < b) (h₂ : b < c) (h₃ : c < d) (h₄ : d < e) (hN : e < N) :
    univ.biUnion (bands N a b c d e) = range N \ {a,b,c,d,e} := by
  ext x
  simp [bands,Fin.exists_fin_succ]
  omega

theorem sum_parts {ι : Type*} [Fintype ι] (R : ι → Finset ℕ) (D : Finset ℕ)
    (dis : ∀ i j, i ≠ j → Disjoint (R i) (R j)) (sub : D ⊆ univ.biUnion R) :
    (∑ i, (D ∩ R i).card) = D.card := by
  classical
  have eq : univ.biUnion (fun i => D ∩ R i) = D := by
    ext x
    constructor
    · intro h
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      exact (mem_inter.mp hi).1
    · intro h
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp (sub h)
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_inter.mpr ⟨h,hi⟩⟩
  calc
    _ = (univ.biUnion (fun i => D ∩ R i)).card := by
      symm
      apply card_biUnion
      intro i _ j _ ne
      exact (dis i j ne).mono inter_subset_right inter_subset_right
    _ = _ := congrArg Finset.card eq

theorem retained_gap {N x y : ℕ} (D : Finset ℕ) (hi : y < N) :
    gap (range N \ D) x y + (D ∩ Ioo x y).card = y-x-1 := by
  have eq : ((range N \ D).filter (fun j => x < j ∧ j < y)) = Ioo x y \ (D ∩ Ioo x y) := by
    ext j
    simp only [mem_filter,mem_sdiff,mem_range,mem_Ioo,mem_inter]
    grind
  rw [gap,eq,card_sdiff_of_subset inter_subset_right,Nat.sub_add_cancel
    (card_le_card (inter_subset_right (s₁:=D) (s₂:=Ioo x y))),Nat.card_Ioo]

end APCompression

namespace APCompression
open Finset

def smallest (p q r s : ℕ) := min (min p q) (min r s)
def excess (p q r s : ℕ) :=
  let m := smallest p q r s
  (p-m) + (q-m) + (r-m) + (s-m)

private theorem profile_forced {p q r s n x y z w v : ℕ}
    (a : n+x=p) (b : n+y=q) (c : n+z=r) (d : n+w=s) (tot : x+y+z+w+v=2) :
    n=smallest p q r s ∧ excess p q r s ≤ 2 ∧ v=2-excess p q r s := by
  unfold excess smallest
  dsimp only
  omega

def interiorEqual (R : Fin 5 → Finset ℕ) (D : Finset ℕ) :=
  let left := fun i => (R i).card-(D ∩ R i).card
  left 0 = left 1 ∧ left 1 = left 2 ∧ left 2 = left 3

open scoped Classical in
/-- Exact count of pairs of deletions equalizing four intervening regions.
The fifth region is exterior to the five selected points. -/
theorem two_site_regions (R : Fin 5 → Finset ℕ)
    (dis : ∀ i j, i ≠ j → Disjoint (R i) (R j)) :
    let p := (R 0).card
    let q := (R 1).card
    let r := (R 2).card
    let s := (R 3).card
    let m := smallest p q r s
    let h := excess p q r s
    (((univ.biUnion R).powersetCard 2).filter (interiorEqual R)).card =
      if h ≤ 2 then p.choose (p-m) * q.choose (q-m) * r.choose (r-m) * s.choose (s-m) *
        (R 4).card.choose (2-h) else 0 := by
  classical
  dsimp only
  let p := (R 0).card
  let q := (R 1).card
  let r := (R 2).card
  let s := (R 3).card
  let m := smallest p q r s
  let h := excess p q r s
  let target : Fin 5 → ℕ := ![p-m,q-m,r-m,s-m,2-h]
  have size (D : Finset ℕ) (sub : D ⊆ univ.biUnion R) :
      (D ∩ R 0).card + (D ∩ R 1).card + (D ∩ R 2).card + (D ∩ R 3).card +
        (D ∩ R 4).card = D.card := by
    have eq := sum_parts R D dis sub
    simpa [Fin.sum_univ_succ,Nat.add_assoc] using eq
  have bounded (D : Finset ℕ) (i : Fin 5) : (D ∩ R i).card ≤ (R i).card :=
    card_le_card inter_subset_right
  have forced (D : Finset ℕ) (sub : D ⊆ univ.biUnion R) (sz : D.card=2)
      (equal : interiorEqual R D) : h ≤ 2 ∧ ∀ i, (D ∩ R i).card = target i := by
    unfold interiorEqual at equal
    dsimp only at equal
    obtain ⟨e₁,e₂,e₃⟩ := equal
    have tot := (size D sub).trans sz
    have A := bounded D 0
    have B := bounded D 1
    have C := bounded D 2
    have E := bounded D 3
    let n := p-(D ∩ R 0).card
    have a : n+(D ∩ R 0).card=p := Nat.sub_add_cancel A
    have b : n+(D ∩ R 1).card=q := by dsimp [n,p,q]; omega
    have c : n+(D ∩ R 2).card=r := by dsimp [n,p,r]; omega
    have d : n+(D ∩ R 3).card=s := by dsimp [n,p,s]; omega
    obtain ⟨hm,hh,hv⟩ := profile_forced a b c d tot
    change n=m at hm
    refine ⟨hh,?_⟩
    intro i
    fin_cases i <;> simp [target] <;> omega
  by_cases hh : h ≤ 2
  · rw [if_pos hh]
    have eq : ((univ.biUnion R).powersetCard 2).filter (interiorEqual R) =
        ((univ.biUnion R).powerset).filter (fun D => ∀ i, (D ∩ R i).card = target i) := by
      ext D
      constructor
      · intro hD
        obtain ⟨hD,equal⟩ := mem_filter.mp hD
        obtain ⟨sub,sz⟩ := mem_powersetCard.mp hD
        exact mem_filter.mpr ⟨mem_powerset.mpr sub,(forced D sub sz equal).2⟩
      · intro hD
        obtain ⟨hD,hi⟩ := mem_filter.mp hD
        have sub := mem_powerset.mp hD
        have total := size D sub
        have a := hi 0
        have b := hi 1
        have c := hi 2
        have d := hi 3
        have v := hi 4
        simp [target] at a b c d v
        have mp : m ≤ p ∧ m ≤ q ∧ m ≤ r ∧ m ≤ s := by unfold m smallest; omega
        have subtr : h = (p-m)+(q-m)+(r-m)+(s-m) := rfl
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,by omega⟩,?_⟩
        change p-_ = q-_ ∧ q-_ = r-_ ∧ r-_ = s-_
        omega
    rw [eq]
    calc
      _ = ∏ i, (R i).card.choose (target i) := by
        convert! region_count R target dis using 2
        ext D
        simp only [mem_filter,mem_powerset]
      _ = _ := by simp [target,Fin.prod_univ_succ,p,q,r,s,m,h,Nat.mul_assoc]
  · rw [if_neg hh,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro D hD
    obtain ⟨hD,equal⟩ := mem_filter.mp hD
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hD
    exact hh (forced D sub sz equal).1

end APCompression

namespace APCompression
open Finset RothThinning
open scoped Classical

/-- A fixed five-point subsequence is equally spaced in retained rank, using the
four gaps between its retained endpoints. -/
def equalRankGaps (S : Finset ℕ) (a b c d e : ℕ) : Prop :=
  rank S b - rank S a = rank S c - rank S b ∧
  rank S c - rank S b = rank S d - rank S c ∧
  rank S d - rank S c = rank S e - rank S d

def weight (N a b c d e : ℕ) : ℕ :=
  let p := b-a-1
  let q := c-b-1
  let r := d-c-1
  let s := e-d-1
  let m := smallest p q r s
  let h := excess p q r s
  if h ≤ 2 then p.choose (p-m) * q.choose (q-m) * r.choose (r-m) * s.choose (s-m) *
    (N-(e+1-a)).choose (2-h) else 0

/-- Exact multiplicity for two arbitrary deletions, including the case
where the original five points were already an arithmetic progression. -/
theorem pair_multiplicity {N a b c d e : ℕ}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (hn : e < N) :
    (((range N \ {a,b,c,d,e}).powersetCard 2).filter
      (fun D => equalRankGaps (range N \ D) a b c d e)).card = weight N a b c d e := by
  let R := bands N a b c d e
  have un := union_bands ab bc cd de hn
  have eq : ((range N \ {a,b,c,d,e}).powersetCard 2).filter
      (fun D => equalRankGaps (range N \ D) a b c d e) =
      ((univ.biUnion R).powersetCard 2).filter (interiorEqual R) := by
    change _ = ((univ.biUnion (bands N a b c d e)).powersetCard 2).filter _
    rw [un]
    apply filter_congr
    intro D hD
    have sub := (mem_powersetCard.mp hD).1
    have retained {x : ℕ} (hx : x ∈ ({a,b,c,d,e} : Finset ℕ)) (lt : x < N) :
        x ∈ range N \ D := mem_sdiff.mpr ⟨mem_range.mpr lt,fun h => (mem_sdiff.mp (sub h)).2 hx⟩
    have a₁ := rank_gap (retained (x:=a) (by simp) (by omega)) ab
    have a₂ := rank_gap (retained (x:=b) (by simp) (by omega)) bc
    have a₃ := rank_gap (retained (x:=c) (by simp) (by omega)) cd
    have a₄ := rank_gap (retained (x:=d) (by simp) (by omega)) de
    have b₁ := retained_gap (x:=a) (y:=b) D (by omega : b < N)
    have b₂ := retained_gap (x:=b) (y:=c) D (by omega : c < N)
    have b₃ := retained_gap (x:=c) (y:=d) D (by omega : d < N)
    have b₄ := retained_gap (x:=d) (y:=e) D hn
    simp [equalRankGaps,interiorEqual,R,bands,Nat.card_Ioo]
    omega
  rw [eq,two_site_regions R (band_disjoint ab bc cd de)]
  have hI : Icc a e ⊆ range N := fun _ h => mem_range.mpr ((mem_Icc.mp h).2.trans_lt hn)
  simp [R,bands,weight,card_sdiff_of_subset hI,Nat.card_Ioo]

end APCompression

/- # The two-deletion bound for five-term progressions -/
namespace APCompression
open Finset RothThinning
open scoped Classical

noncomputable def quintuples (A : Finset ℕ) : Finset (Fin 5 → ℕ) :=
  (Fintype.piFinset fun _ : Fin 5 => A).filter StrictMono

def fires (S : Finset ℕ) (f : Fin 5 → ℕ) : Prop :=
  (∀ i, f i ∈ S) ∧ equalRankGaps S (f 0) (f 1) (f 2) (f 3) (f 4)

private theorem five_bound (A S : Finset ℕ) :
    (A ∩ S).card ≤ Erdos142.r 5 S.card + ((quintuples A).filter (fires S)).card := by
  classical
  let F := (quintuples A).filter (fires S)
  let C := F.image (fun f => f 0)
  have h : (A ∩ S).card ≤ Erdos142.r 5 S.card + C.card := by
    apply transversal_bound
    intro T hT
    obtain ⟨sub,hAP⟩ := mem_filter.mp hT
    have sub := mem_powerset.mp sub
    obtain ⟨a,d,sz,rows⟩ := hAP
    have step : d ≠ 0 := by
      rintro rfl
      have single : ((T.image (position S) : Finset ℕ) : Set ℕ) = {a} := by
        rw [rows]
        ext x
        simp only [Set.mem_ofPred_eq,Set.mem_singleton_iff,smul_zero,add_zero,exists_prop]
        exact ⟨fun ⟨_,_,h⟩ => h.symm,fun h => ⟨0,by norm_num,h.symm⟩⟩
      rw [single] at sz
      norm_num at sz
    have terms (i : Fin 5) : ∃ x ∈ T, position S x = a+i.val*d := by
      apply mem_image.mp
      change a+i.val*d ∈ ((T.image (position S) : Finset ℕ) : Set ℕ)
      rw [rows]
      exact ⟨i,by exact_mod_cast i.isLt,by simp⟩
    choose f inside val using terms
    have inT (i : Fin 5) : f i ∈ A ∩ S := sub (inside i)
    have mono : StrictMono f := by
      intro i j hj
      have lt : a+i.val*d < a+j.val*d := Nat.add_lt_add_left
        (Nat.mul_lt_mul_of_pos_right (show i.val < j.val from hj) (by omega)) _
      rw [←val i,←val j] at lt
      change rank S (f i)+1 < rank S (f j)+1 at lt
      rcases lt_trichotomy (f i) (f j) with h|h|h
      · exact h
      · rw [h] at lt; omega
      · have := strict_rank (mem_inter.mp (inT j)).2 h
        omega
    have diff : equalRankGaps S (f 0) (f 1) (f 2) (f 3) (f 4) := by
      have t₀ := val 0
      have t₁ := val 1
      have t₂ := val 2
      have t₃ := val 3
      have t₄ := val 4
      norm_num [position] at t₀ t₁ t₂ t₃ t₄
      unfold equalRankGaps
      omega
    have inF : f ∈ F := mem_filter.mpr ⟨mem_filter.mpr ⟨
      Fintype.mem_piFinset.mpr (fun i => (mem_inter.mp (inT i)).1),mono⟩,
      fun i => (mem_inter.mp (inT i)).2,diff⟩
    exact ⟨f 0,inside 0,mem_image.mpr ⟨f,inF,rfl⟩⟩
  exact h.trans (Nat.add_le_add_left card_image_le _)

private theorem frequency {A : Finset ℕ} {N : ℕ} (sub : A ⊆ range N)
    (f : Fin 5 → ℕ) (hf : f ∈ quintuples A) :
    (((range N).powersetCard 2).filter (fun D => fires (range N \ D) f)).card =
      weight N (f 0) (f 1) (f 2) (f 3) (f 4) := by
  classical
  obtain ⟨hi,ord⟩ := mem_filter.mp hf
  have incl (i : Fin 5) : f i ∈ range N := sub (Fintype.mem_piFinset.mp hi i)
  let E : Finset ℕ := {f 0,f 1,f 2,f 3,f 4}
  have same : ((range N).powersetCard 2).filter (fun D => fires (range N \ D) f) =
    ((range N \ E).powersetCard 2).filter (fun D =>
      equalRankGaps (range N \ D) (f 0) (f 1) (f 2) (f 3) (f 4)) := by
    apply Finset.ext
    intro D
    constructor
    · intro good
      obtain ⟨base,hit⟩ := mem_filter.mp good
      obtain ⟨hD,sz⟩ := mem_powersetCard.mp base
      obtain ⟨hs,eq⟩ := hit
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,sz⟩,eq⟩
      intro x hx
      refine mem_sdiff.mpr ⟨hD hx,?_⟩
      intro h
      simp only [E,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl|rfl <;>
        first | exact (mem_sdiff.mp (hs 0)).2 hx | exact (mem_sdiff.mp (hs 1)).2 hx |
          exact (mem_sdiff.mp (hs 2)).2 hx | exact (mem_sdiff.mp (hs 3)).2 hx |
          exact (mem_sdiff.mp (hs 4)).2 hx
    · intro good
      obtain ⟨base,eq⟩ := mem_filter.mp good
      obtain ⟨hD,sz⟩ := mem_powersetCard.mp base
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hD.trans sdiff_subset,sz⟩,?_,eq⟩
      intro i
      refine mem_sdiff.mpr ⟨incl i,fun h => (mem_sdiff.mp (hD h)).2 ?_⟩
      fin_cases i <;> simp [E]
  rw [same]
  exact pair_multiplicity (ord (by decide : (0 : Fin 5) < 1))
    (ord (by decide : (1 : Fin 5) < 2)) (ord (by decide : (2 : Fin 5) < 3))
    (ord (by decide : (3 : Fin 5) < 4)) (mem_range.mp (incl 4))

/-- The two-deletion budget for uncompressed five-point configurations. -/
theorem five_budget {A : Finset ℕ} {N : ℕ} (sub : A ⊆ range N) :
    N.choose 2 * A.card ≤
      N.choose 2 * Erdos142.r 5 (N-2) + A.card * (N-1) +
        ∑ f ∈ quintuples A, weight N (f 0) (f 1) (f 2) (f 3) (f 4) := by
  classical
  let masks := (range N).powersetCard 2
  have localBound : ∀ D ∈ masks, A.card ≤ Erdos142.r 5 (N-2) +
      (A.filter fun x => x ∈ D).card + ((quintuples A).filter (fires (range N \ D))).card := by
    intro D hD
    obtain ⟨hD,sd⟩ := mem_powersetCard.mp hD
    have b := five_bound A (range N \ D)
    rw [card_sdiff_of_subset hD,card_range,sd] at b
    have split : A = (A ∩ (range N \ D)) ∪ (A.filter fun x => x ∈ D) := by
      ext x
      have h := @sub x
      simp only [mem_union,mem_inter,mem_sdiff,mem_filter]
      tauto
    have total := (congrArg Finset.card split).le.trans (card_union_le _ _)
    omega
  have bound := sum_le_sum localBound
  have deleted : (∑ D ∈ masks,(A.filter fun x => x ∈ D).card) = A.card*(N-1) := by
    calc
      _ = ∑ x ∈ A,(masks.filter fun D => x ∈ D).card := by simp only [card_filter]; exact sum_comm
      _ = ∑ _ ∈ A,(N-1) := by
        apply sum_congr rfl
        intro x hx
        simpa [masks] using masks_through_point (sub hx) 1
      _ = _ := by simp
  have freq : (∑ D ∈ masks,((quintuples A).filter (fires (range N \ D))).card) =
      ∑ f ∈ quintuples A,weight N (f 0) (f 1) (f 2) (f 3) (f 4) := by
    calc
      _ = ∑ f ∈ quintuples A,(masks.filter fun D => fires (range N \ D) f).card := by
        simp only [card_filter]
        exact sum_comm
      _ = _ := sum_congr rfl (frequency sub)
  rw [sum_add_distrib,sum_add_distrib,deleted,freq] at bound
  simpa [masks] using bound

theorem score_117 {A : Finset ℕ} (sub : A ⊆ range 117) (sz : A.card = 69)
    (h115 : Erdos142.r 5 115 ≤ 67) :
    5568 ≤ ∑ f ∈ quintuples A,weight 117 (f 0) (f 1) (f 2) (f 3) (f 4) := by
  have h := five_budget sub
  rw [sz] at h
  norm_num [Nat.choose] at h
  omega

end APCompression
