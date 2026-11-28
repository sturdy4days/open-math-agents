import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Tactic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Choose.Basic

/-!
# Counting progressions created by arbitrary site deletions

Averaging over all retention masks of size M gives explicit binomial
weights for each input triple. With two deletions from a progression-free
input, only triples whose consecutive gaps differ by one or two contribute.
-/

namespace RothThinning
open Finset

def rank (S : Finset ℕ) (x : ℕ) : ℕ := (S.filter (·<x)).card

theorem strict_rank {S : Finset ℕ} {x y : ℕ} (hx : x∈S) (xy : x<y) :
    rank S x < rank S y := by
  apply card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_,?_⟩
  · intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans xy⟩
  intro eq
  have key : x∈S.filter (·<y) := mem_filter.mpr ⟨hx,xy⟩
  rw [←eq] at key
  exact (lt_irrefl x) (mem_filter.mp key).2

theorem rank_lt {S : Finset ℕ} {x : ℕ} (hx : x∈S) : rank S x < S.card := by
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  refine ⟨filter_subset _ _,?_⟩
  intro eq
  have key := hx
  rw [←eq] at key
  exact (lt_irrefl x) (mem_filter.mp key).2

def gap (S : Finset ℕ) (x y : ℕ) : ℕ := (S.filter (fun i => x < i ∧ i < y)).card

theorem rank_gap {S : Finset ℕ} {x y : ℕ} (hx : x∈S) (xy : x<y) :
    rank S y=rank S x+1+gap S x y := by
  let a := S.filter (·<x)
  let b := S.filter (fun i => x < i ∧ i < y)
  have eq : S.filter (·<y) = (insert x a)∪b := by
    ext i
    simp only [mem_filter,mem_union,mem_insert,a,b]
    by_cases same : i=x
    · subst i; simp [hx,xy]
    · by_cases hi : i∈S <;> simp [hi,same]; omega
  have dis : Disjoint (insert x a) b := by
    rw [disjoint_left]
    intro i hi hj
    simp only [mem_insert,mem_filter,a,b] at hi hj
    omega
  have xa : x∉a := by simp [a]
  rw [rank,eq,card_union_of_disjoint dis,card_insert_of_notMem xa]
  rfl

theorem rank_progression {S : Finset ℕ} {x y z : ℕ}
    (hx : x∈S) (hy : y∈S) (xy : x<y) (yz : y<z) :
    rank S x+rank S z=rank S y+rank S y ↔ gap S x y=gap S y z := by
  have a := rank_gap hx xy
  have b := rank_gap hy yz
  omega

def triples (A S : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((A∩S) ×ˢ ((A∩S) ×ˢ (A∩S))).filter (fun p =>
    p.1<p.2.1 ∧ p.2.1<p.2.2 ∧ gap S p.1 p.2.1=gap S p.2.1 p.2.2)

/-- Every mask retains at most R(|S|) points once one midpoint per newly
formed progression is removed, even when the input set is arbitrary. -/
theorem mask_bound (A S : Finset ℕ) :
    (A∩S).card ≤ rothNumberNat S.card + ((triples A S).image (fun p => p.2.1)).card := by
  let U := A∩S
  let C := (triples A S).image (fun p => p.2.1)
  let B := U \ C
  have sub (x : ℕ) (hx : x∈B) : x∈S := (mem_inter.mp (mem_sdiff.mp hx).1).2
  have act {x y z : ℕ} (hx : x∈B) (hy : y∈B) (hz : z∈B) (xy : x<y) (yz : y<z)
      (eq : rank S x+rank S z=rank S y+rank S y) : False := by
    have key : (x,y,z)∈triples A S := by
      apply mem_filter.mpr
      exact ⟨mem_product.mpr ⟨(mem_sdiff.mp hx).1,mem_product.mpr ⟨(mem_sdiff.mp hy).1,(mem_sdiff.mp hz).1⟩⟩,
        xy,yz,(rank_progression (sub _ hx) (sub _ hy) xy yz).mp eq⟩
    exact (mem_sdiff.mp hy).2 (mem_image.mpr ⟨(x,y,z),key,rfl⟩)
  have inj : Set.InjOn (rank S) (B:Set ℕ) := by
    intro x hx y hy eq
    rcases lt_trichotomy x y with h|h|h
    · exact False.elim ((strict_rank (sub _ hx) h).ne eq)
    · exact h
    · exact False.elim ((strict_rank (sub _ hy) h).ne eq.symm)
  have free : ThreeAPFree ((B.image (rank S):Finset ℕ):Set ℕ) := by
    intro a ha b hb c hc eq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
    by_contra ne
    have mono {i j : ℕ} (hi : i∈B) (hj : j∈B) : i<j ↔ rank S i<rank S j := by
      refine ⟨strict_rank (sub _ hi),?_⟩
      intro h
      rcases lt_trichotomy i j with p|rfl|p
      · exact p
      · omega
      · have q := strict_rank (sub _ hj) p
        omega
    rcases lt_or_gt_of_ne ne with forward|back
    · exact act hx hy hz ((mono hx hy).mpr forward) ((mono hy hz).mpr (by omega)) eq
    · exact act hz hy hx ((mono hz hy).mpr (by omega)) ((mono hy hx).mpr back) (by omega)
  have size := ThreeAPFree.le_rothNumberNat (B.image (rank S)) free (n:=S.card)
    (fun _ h => by obtain ⟨x,hx,rfl⟩ := mem_image.mp h; exact rank_lt (sub _ hx)) (card_image_of_injOn inj)
  have cover : U⊆B∪C := by
    intro x hx
    by_cases inside : x∈C
    · exact mem_union_right _ inside
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,inside⟩)
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_right size _))

end RothThinning

namespace RothThinning

open Finset

theorem masks_through_point {U : Finset ℕ} {x : ℕ} (hx : x∈U) (m : ℕ) :
    ((U.powersetCard (m+1)).filter (fun S => x∈S)).card = (U.card-1).choose m := by
  let F := (U.erase x).powersetCard m
  have miss {T : Finset ℕ} (h : T∈F) : x∉T := fun xt => (notMem_erase x U) ((mem_powersetCard.mp h).1 xt)
  have sets : (U.powersetCard (m+1)).filter (fun S => x∈S) = F.image (insert x) := by
    ext S
    constructor
    · intro hs
      obtain ⟨sz,xS⟩ := mem_filter.mp hs
      obtain ⟨inc,card⟩ := mem_powersetCard.mp sz
      apply mem_image.mpr
      refine ⟨S.erase x,mem_powersetCard.mpr ⟨erase_subset_erase _ inc,?_⟩,insert_erase xS⟩
      rw [card_erase_of_mem xS,card]; omega
    · intro hs
      obtain ⟨T,hT,rfl⟩ := mem_image.mp hs
      obtain ⟨sub,card⟩ := mem_powersetCard.mp hT
      apply mem_filter.mpr
      refine ⟨mem_powersetCard.mpr ⟨insert_subset hx (sub.trans (erase_subset _ _)),?_⟩,mem_insert_self _ _⟩
      rw [card_insert_of_notMem (miss hT),card]
  have inj : Set.InjOn (insert x) (F:Set (Finset ℕ)) := by
    intro S hS T hT eq
    have drop := congrArg (fun V : Finset ℕ => V.erase x) eq
    simpa only [erase_insert (miss hS),erase_insert (miss hT)] using drop
  rw [sets,card_image_of_injOn inj,card_powersetCard,card_erase_of_mem hx]

private theorem flip {α β : Type*} (s : Finset α) (t : Finset β)
    (rel : α → β → Prop) [DecidableRel rel] :
    (∑ a∈s,(t.filter (rel a)).card) = ∑ b∈t,(s.filter (fun a => rel a b)).card := by
  simp only [card_filter]
  exact sum_comm

/-- All increasing triples of the input, regardless of which sites are later retained. -/
def ordered (A : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (A ×ˢ (A ×ˢ A)).filter (fun p => p.1<p.2.1 ∧ p.2.1<p.2.2)

def survives (S : Finset ℕ) (p : ℕ × ℕ × ℕ) : Prop :=
  p.1∈S ∧ p.2.1∈S ∧ p.2.2∈S ∧ gap S p.1 p.2.1=gap S p.2.1 p.2.2

private instance decSurvives (S : Finset ℕ) (p : ℕ × ℕ × ℕ) : Decidable (survives S p) := by
  unfold survives; infer_instance

private theorem triple_split (A S : Finset ℕ) : triples A S = (ordered A).filter (survives S) := by
  ext p
  rcases p with ⟨x,y,z⟩
  simp only [triples,ordered,mem_filter,mem_product,mem_inter,survives]
  tauto

/-- Count all retained appearances of A and use at most one deletion per
rank-progression. The rightmost sum can be evaluated from the two gaps. -/
theorem averaged_mask_bound {A U : Finset ℕ} (sub : A⊆U) (m : ℕ) :
    A.card*(U.card-1).choose m ≤ U.card.choose (m+1)*rothNumberNat (m+1) +
      ∑ p∈ordered A,((U.powersetCard (m+1)).filter (fun S => survives S p)).card := by
  let masks := U.powersetCard (m+1)
  have pointwise : ∀ S∈masks, (A.filter (fun x => x∈S)).card ≤
      rothNumberNat (m+1) + ((ordered A).filter (survives S)).card := by
    intro S hS
    have eq : A.filter (fun x => x∈S) = A∩S := by ext x; simp
    rw [eq,←triple_split,←(mem_powersetCard.mp hS).2]
    exact (mask_bound A S).trans (Nat.add_le_add_left card_image_le _)
  have all := sum_le_sum pointwise
  have freq : (∑ S∈masks,(A.filter (fun x => x∈S)).card) = A.card*(U.card-1).choose m := by
    rw [flip]
    calc
      _ = ∑ _∈A,(U.card-1).choose m := sum_congr rfl (fun x hx => masks_through_point (sub hx) m)
      _ = _ := by simp
  rw [freq,sum_add_distrib,flip (rel:=survives)] at all
  simpa [masks] using all

end RothThinning

namespace RothThinning
open Finset

private def outside (N x z : ℕ) := range N \ Icc x z
private abbrev Piece := Finset ℕ × Finset ℕ × Finset ℕ
private def joinMask (x y z : ℕ) (p : Piece) := {x,y,z} ∪ p.1 ∪ p.2.1 ∪ p.2.2
private def cutMask (N x y z : ℕ) (S : Finset ℕ) : Piece :=
  (S ∩ Ioo x y, S ∩ Ioo y z, S ∩ outside N x z)

private lemma gap_inter (S : Finset ℕ) (a b : ℕ) : gap S a b=(S ∩ Ioo a b).card := by
  unfold gap
  congr 1
  ext i
  simp

private lemma cut_join {N x y z : ℕ} (xy : x < y) (yz : y < z) {p : Piece}
    (hA : p.1 ⊆ Ioo x y) (hB : p.2.1 ⊆ Ioo y z) (hC : p.2.2 ⊆ outside N x z) :
    cutMask N x y z (joinMask x y z p)=p := by
  rcases p with ⟨A,B,C⟩
  change A ⊆ Ioo x y at hA; change B ⊆ Ioo y z at hB; change C ⊆ outside N x z at hC
  apply Prod.ext
  · ext i
    have a : i∈A → x < i ∧ i < y := fun h => mem_Ioo.mp (hA h)
    have b : i∈B → y < i ∧ i < z := fun h => mem_Ioo.mp (hB h)
    have c : i∈C → ¬(x ≤ i ∧ i ≤ z) := fun h hI => (mem_sdiff.mp (hC h)).2 (mem_Icc.mpr hI)
    simp only [cutMask,joinMask,mem_inter,mem_union,mem_insert,mem_singleton,mem_Ioo]
    grind
  · apply Prod.ext <;> ext i <;>
      have a : i∈A → x < i ∧ i < y := fun h => mem_Ioo.mp (hA h) <;>
      have b : i∈B → y < i ∧ i < z := fun h => mem_Ioo.mp (hB h) <;>
      have c : i∈C → i < N ∧ ¬(x ≤ i ∧ i ≤ z) := fun h =>
        ⟨mem_range.mp (mem_sdiff.mp (hC h)).1,fun hI => (mem_sdiff.mp (hC h)).2 (mem_Icc.mpr hI)⟩ <;>
      simp only [cutMask,joinMask,outside,mem_inter,mem_union,mem_insert,mem_singleton,
        mem_Ioo,mem_Icc,mem_sdiff,mem_range] <;> grind

private lemma join_cut {N x y z : ℕ} {S : Finset ℕ} (h : S ⊆ range N)
    (hx : x∈S) (hy : y∈S) (hz : z∈S) : joinMask x y z (cutMask N x y z S)=S := by
  ext i
  have inRange : i∈S → i < N := fun hi => mem_range.mp (h hi)
  simp only [joinMask,cutMask,outside,mem_union,mem_inter,mem_insert,mem_singleton,
    mem_sdiff,mem_range,mem_Icc,mem_Ioo]
  grind

private lemma join_size {N x y z : ℕ} (xy : x < y) (yz : y < z) {p : Piece}
    (hA : p.1 ⊆ Ioo x y) (hB : p.2.1 ⊆ Ioo y z) (hC : p.2.2 ⊆ outside N x z) :
    (joinMask x y z p).card=3+p.1.card+p.2.1.card+p.2.2.card := by
  let T : Finset ℕ := {x,y,z}
  have dA : Disjoint T p.1 := by
    refine disjoint_left.mpr fun i hi hj => ?_
    have := mem_Ioo.mp (hA hj)
    simp only [T,mem_insert,mem_singleton] at hi; grind
  have dB : Disjoint (T ∪ p.1) p.2.1 := by
    refine disjoint_left.mpr fun i hi hj => ?_
    have := mem_Ioo.mp (hB hj)
    have h : i∈p.1 → x < i ∧ i < y := fun v => mem_Ioo.mp (hA v)
    simp only [T,mem_union,mem_insert,mem_singleton] at hi; grind
  have dC : Disjoint (T ∪ p.1 ∪ p.2.1) p.2.2 := by
    refine disjoint_left.mpr fun i hi hj => (mem_sdiff.mp (hC hj)).2 (mem_Icc.mpr ?_)
    have a : i∈p.1 → x < i ∧ i < y := fun v => mem_Ioo.mp (hA v)
    have b : i∈p.2.1 → y < i ∧ i < z := fun v => mem_Ioo.mp (hB v)
    simp only [T,mem_union,mem_insert,mem_singleton] at hi; grind
  change (T ∪ p.1 ∪ p.2.1 ∪ p.2.2).card = _
  rw [card_union_of_disjoint dC,card_union_of_disjoint dB,card_union_of_disjoint dA]
  simp [T,xy.ne,yz.ne,(xy.trans yz).ne]

private def masks (N M x y z : ℕ) := ((range N).powersetCard M).filter
  (fun S => x∈S ∧ y∈S ∧ z∈S ∧ gap S x y=gap S y z)

private lemma slice {N M x y z j : ℕ} (xy : x < y) (yz : y < z) (hn : z < N) (hj : 3+2*j ≤ M) :
    ((masks N M x y z).filter (fun S => gap S x y=j)).card =
      (y-x-1).choose j * (z-y-1).choose j * (N-(z+1-x)).choose (M-(3+2*j)) := by
  let family : Finset Piece := (Ioo x y).powersetCard j ×ˢ
    ((Ioo y z).powersetCard j ×ˢ (outside N x z).powersetCard (M-(3+2*j)))
  have bij : ((masks N M x y z).filter (fun S => gap S x y=j)).card = family.card := by
    apply card_nbij' (cutMask N x y z) (joinMask x y z)
    · intro S h
      obtain ⟨⟨h0,hx,hy,hz,he⟩,hg⟩ := mem_filter.mp h |>.imp_left mem_filter.mp
      obtain ⟨sub,card⟩ := mem_powersetCard.mp h0
      have a := @inter_subset_right ℕ _ S (Ioo x y)
      have b := @inter_subset_right ℕ _ S (Ioo y z)
      have c := @inter_subset_right ℕ _ S (outside N x z)
      have sz := join_size (p:=cutMask N x y z S) xy yz a b c
      rw [join_cut sub hx hy hz,card] at sz
      rw [gap_inter] at hg; rw [gap_inter,gap_inter] at he
      change M=3+(S∩Ioo x y).card+(S∩Ioo y z).card+(S∩outside N x z).card at sz
      apply mem_product.mpr
      dsimp only [cutMask]
      exact ⟨mem_powersetCard.mpr ⟨a,hg⟩,mem_product.mpr ⟨mem_powersetCard.mpr ⟨b,by change (S∩Ioo y z).card=j; omega⟩,
        mem_powersetCard.mpr ⟨c,by change (S∩outside N x z).card=M-(3+2*j); omega⟩⟩⟩
    · intro p h
      obtain ⟨ha,hbc⟩ := mem_product.mp h
      obtain ⟨hb,hc⟩ := mem_product.mp hbc
      obtain ⟨a,ac⟩ := mem_powersetCard.mp ha
      obtain ⟨b,bc⟩ := mem_powersetCard.mp hb
      obtain ⟨c,cc⟩ := mem_powersetCard.mp hc
      let S := joinMask x y z p
      have cut := cut_join xy yz a b c
      have left : gap S x y=j := by rw [gap_inter]; exact (congrArg (fun q : Piece => q.1.card) cut).trans ac
      have right : gap S y z=j := by rw [gap_inter]; exact (congrArg (fun q : Piece => q.2.1.card) cut).trans bc
      have size := join_size xy yz a b c
      rw [ac,bc,cc] at size
      have sub : S ⊆ range N := by
        intro i hi
        simp only [S,joinMask,mem_union,mem_insert,mem_singleton] at hi
        have ha : i∈p.1 → x < i ∧ i < y := fun h => mem_Ioo.mp (a h)
        have hb : i∈p.2.1 → y < i ∧ i < z := fun h => mem_Ioo.mp (b h)
        have hc : i∈p.2.2 → i < N := fun h => mem_range.mp (mem_sdiff.mp (c h)).1
        apply mem_range.mpr; grind
      apply mem_filter.mpr
      exact ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,by omega⟩,by simp [joinMask],by simp [joinMask],
        by simp [joinMask],left.trans right.symm⟩,left⟩
    · intro S h
      have hmem := mem_filter.mp (mem_filter.mp h).1
      exact join_cut (mem_powersetCard.mp hmem.1).1 hmem.2.1 hmem.2.2.1 hmem.2.2.2.1
    · intro p h
      obtain ⟨ha,hbc⟩ := mem_product.mp h
      obtain ⟨hb,hc⟩ := mem_product.mp hbc
      exact cut_join xy yz (mem_powersetCard.mp ha).1 (mem_powersetCard.mp hb).1 (mem_powersetCard.mp hc).1
  have extCard : (outside N x z).card = N-(z+1-x) := by
    have sub : Icc x z ⊆ range N := fun i hi => mem_range.mpr ((mem_Icc.mp hi).2.trans_lt hn)
    simp [outside,card_sdiff_of_subset sub]
  simpa only [family,card_product,card_powersetCard,Nat.card_Ioo,extCard,Nat.mul_assoc] using bij

/-- Number of M-element retention masks carrying an ordered triple into an
arithmetic progression of ranks. The upper summation cutoff also handles M < 3. -/
theorem mask_multiplicity {N M x y z : ℕ} (xy : x < y) (yz : y < z) (hn : z < N) :
    (((range N).powersetCard M).filter (fun S => x∈S ∧ y∈S ∧ z∈S ∧ gap S x y=gap S y z)).card =
      ∑ j ∈ range ((M-1)/2),
        (y-x-1).choose j * (z-y-1).choose j * (N-(z+1-x)).choose (M-(3+2*j)) := by
  change (masks N M x y z).card = _
  have maps : Set.MapsTo (fun S => gap S x y) (masks N M x y z) (range ((M-1)/2)) := by
    intro S h
    obtain ⟨h0,hx,hy,hz,he⟩ := mem_filter.mp h
    obtain ⟨sub,card⟩ := mem_powersetCard.mp h0
    have a := @inter_subset_right ℕ _ S (Ioo x y)
    have b := @inter_subset_right ℕ _ S (Ioo y z)
    have c := @inter_subset_right ℕ _ S (outside N x z)
    have sz := join_size (p:=cutMask N x y z S) xy yz a b c
    rw [join_cut sub hx hy hz,card] at sz
    change M=3+(S∩Ioo x y).card+(S∩Ioo y z).card+(S∩outside N x z).card at sz
    apply mem_range.mpr
    rw [gap_inter,gap_inter] at he
    change gap S x y < (M-1)/2
    rw [gap_inter]; omega
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro j hj
  exact slice xy yz hn (by have := mem_range.mp hj; omega)

end RothThinning

namespace RothThinning
open Finset

/-- Binomial count for two deletions, with a and b interior sites on the two
sides of a retained middle and c sites outside the triple. -/
def twoSiteSum (a b c : ℕ) : ℕ :=
  ∑ j ∈ range ((a+b+c)/2), a.choose j * b.choose j * c.choose (a+b+c+1-(3+2*j))

private theorem twoSite_ordered {a b c : ℕ} (ab : a<b) :
    twoSiteSum a b c = if b=a+1 then (a+1)*c else if b=a+2 then (a+2).choose 2 else 0 := by
  unfold twoSiteSum
  have vanish (j : ℕ) (ne : j≠a) :
      a.choose j * b.choose j * c.choose (a+b+c+1-(3+2*j)) = 0 := by
    by_cases big : a<j
    · simp [Nat.choose_eq_zero_of_lt big]
    · have too : c<a+b+c+1-(3+2*j) := by omega
      simp [Nat.choose_eq_zero_of_lt too]
  by_cases occurs : a ∈ range ((a+b+c)/2)
  · rw [sum_eq_single_of_mem a occurs (fun j _ ne => vanish j ne),Nat.choose_self,Nat.one_mul]
    have i := mem_range.mp occurs
    by_cases one : b=a+1
    · have pos : 0<c := by omega
      rw [if_pos one,one,show a+(a+1)+c+1-(3+2*a) = c-1 by omega,
        Nat.choose_symm (show 1≤c by omega),Nat.choose_one_right,Nat.choose_succ_self_right]
    · rw [if_neg one]
      by_cases two : b=a+2
      · rw [if_pos two,two,show a+(a+2)+c+1-(3+2*a) = c by omega,Nat.choose_self,Nat.mul_one]
        rw [←Nat.choose_symm (n:=a+2) (k:=2) (by omega),Nat.add_sub_cancel]
      · rw [if_neg two,Nat.choose_eq_zero_of_lt (show c<a+b+c+1-(3+2*a) by omega),Nat.mul_zero]
  · have i : ¬a<(a+b+c)/2 := fun h => occurs (mem_range.mpr h)
    have one : b=a+1 := by omega
    have z : c=0 := by omega
    rw [if_pos one,show (a+1)*c=0 by simp [z]]
    exact sum_eq_zero fun j hj => vanish j (by intro h; subst j; exact occurs hj)

theorem twoSite_formula {a b c : ℕ} (ne : a≠b) :
    twoSiteSum a b c =
      if b=a+1 ∨ a=b+1 then (min a b+1)*c
      else if b=a+2 ∨ a=b+2 then (min a b+2).choose 2 else 0 := by
  by_cases ab : a<b
  · rw [twoSite_ordered ab,Nat.min_eq_left ab.le]
    split_ifs <;> omega
  · have ba : b<a := by omega
    have swap : twoSiteSum a b c = twoSiteSum b a c := by
      simp only [twoSiteSum,Nat.add_comm a b]
      apply sum_congr rfl
      intro j _
      rw [Nat.mul_comm (a.choose j) (b.choose j)]
    rw [swap,twoSite_ordered ba,Nat.min_eq_right ba.le]
    split_ifs <;> omega

/-- Multiplicity of an ordered triple after deleting two sites. -/
def twoDeleteWeight (N u v : ℕ) : ℕ :=
  if u+1=v ∨ v+1=u then min u v * (N-1-u-v)
  else if u+2=v ∨ v+2=u then (min u v+1).choose 2 else 0

theorem specialize_two_sites {N x y z : ℕ}
    (xy : x<y) (yz : y<z) (hN : z<N) (ne : y-x≠z-y) :
    (∑ j ∈ range (((N-2)-1)/2),
      (y-x-1).choose j * (z-y-1).choose j *
      (N-(z+1-x)).choose (N-2-(3+2*j))) =
    twoDeleteWeight N (y-x) (z-y) := by
  let a := y-x-1
  let b := z-y-1
  let c := N-(z+1-x)
  have size : a+b+c+3=N := by dsimp [a,b,c]; omega
  have equal : (∑ j ∈ range (((N-2)-1)/2),
      (y-x-1).choose j * (z-y-1).choose j *
      (N-(z+1-x)).choose (N-2-(3+2*j))) = twoSiteSum a b c := by
    unfold twoSiteSum
    rw [show N-2-1=a+b+c by omega,show N-2=a+b+c+1 by omega]
  rw [equal,twoSite_formula (by dsimp [a,b]; omega : a≠b)]
  unfold twoDeleteWeight
  have ma : min a b+1 = min (y-x) (z-y) := by dsimp [a,b]; omega
  have mb : min a b+2 = min (y-x) (z-y)+1 := by omega
  have out : c=N-1-(y-x)-(z-y) := by dsimp [c]; omega
  rw [ma,mb,out]
  dsimp only [a,b]
  split_ifs <;> omega

end RothThinning

namespace RothThinning
open Finset

/-- The number of M-site retention masks compatible with a fixed triple. -/
def coefficient (N M x y z : ℕ) : ℕ :=
  ∑ j∈range ((M-1)/2),(y-x-1).choose j * (z-y-1).choose j *
    (N-(z+1-x)).choose (M-(3+2*j))

/-- The averaging proof uses the binomial multiplicity as a separate, independently
checkable finite enumeration lemma. -/
theorem binomial_bound_of_multiplicity
    (multiplicity : ∀ {N M x y z : ℕ}, x<y → y<z → z<N →
      (((range N).powersetCard M).filter (fun S =>
        x∈S ∧ y∈S ∧ z∈S ∧ gap S x y=gap S y z)).card = coefficient N M x y z)
    {A : Finset ℕ} {N : ℕ} (hs : A⊆range N) (m : ℕ) :
    A.card*(N-1).choose m ≤ N.choose (m+1)*rothNumberNat (m+1) +
      ∑ p∈ordered A,coefficient N (m+1) p.1 p.2.1 p.2.2 := by
  have bound := averaged_mask_bound hs m
  simp only [card_range] at bound
  apply bound.trans_eq
  congr 1
  apply sum_congr rfl
  rintro ⟨x,y,z⟩ hp
  obtain ⟨inside,order⟩ := mem_filter.mp hp
  have hz : z<N := mem_range.mp (hs (mem_product.mp (mem_product.mp inside).2).2)
  exact multiplicity order.1 order.2 hz

end RothThinning

namespace RothThinning
open Finset

theorem two_site_from_coefficients
    (bound : ∀ {A : Finset ℕ} {N : ℕ}, A⊆range N → ∀ m : ℕ,
      A.card*(N-1).choose m ≤ N.choose (m+1)*rothNumberNat (m+1) +
        ∑ p∈ordered A,coefficient N (m+1) p.1 p.2.1 p.2.2)
    {A : Finset ℕ} {N : ℕ} (hn : 3≤N) (hs : A⊆range N) (free : ThreeAPFree (A:Set ℕ)) :
    N.choose 2 * (A.card-rothNumberNat (N-2)) ≤ (N-1)*A.card +
      ∑ p∈ordered A,twoDeleteWeight N (p.2.1-p.1) (p.2.2-p.2.1) := by
  have h := bound hs (N-3)
  rw [show N-3+1=N-2 by omega] at h
  have cases : (∑ p∈ordered A,coefficient N (N-2) p.1 p.2.1 p.2.2) =
      ∑ p∈ordered A,twoDeleteWeight N (p.2.1-p.1) (p.2.2-p.2.1) := by
    apply sum_congr rfl
    rintro ⟨x,y,z⟩ hp
    obtain ⟨inside,order⟩ := mem_filter.mp hp
    obtain ⟨hx,hp⟩ := mem_product.mp inside
    obtain ⟨hy,hz⟩ := mem_product.mp hp
    change x<y ∧ y<z at order
    apply specialize_two_sites order.1 order.2 (mem_range.mp (hs hz))
    intro eq
    have bad := free hx hy hz (by omega : x+z=y+y)
    change x=y at bad
    omega
  rw [cases] at h
  have a : (N-1).choose (N-3)=(N-1).choose 2 := by
    simpa only [show N-1-2=N-3 by omega] using Nat.choose_symm (by omega : 2≤N-1)
  have b := Nat.choose_symm (by omega : 2≤N)
  rw [a,b] at h
  have plus : N.choose 2 = (N-1).choose 2 + (N-1) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N≠0)
    rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.succ_sub_one,Nat.add_comm]
  by_cases low : A.card≤rothNumberNat (N-2)
  · simp [Nat.sub_eq_zero_of_le low]
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (le_of_not_ge low)
    have identity : N.choose 2 * A.card =
      A.card*(N-1).choose 2 + (N-1)*A.card := by rw [plus,add_mul,Nat.mul_comm _ A.card]
    rw [hd] at h identity ⊢
    rw [Nat.add_sub_cancel_left]
    rw [Nat.mul_add] at identity
    omega

end RothThinning

namespace RothThinning
open Finset

/-- The exact binomial-weighted necessary inequality for arbitrary retained sets. -/
theorem binomial_bound {A : Finset ℕ} {N : ℕ} (hs : A⊆range N) (m : ℕ) :
    A.card*(N-1).choose m ≤ N.choose (m+1)*rothNumberNat (m+1) +
      ∑ p∈ordered A,coefficient N (m+1) p.1 p.2.1 p.2.2 :=
  binomial_bound_of_multiplicity (fun a b c => mask_multiplicity a b c) hs m

/-- The all-pairs deletion budget in terms of exactly the two possible
nonzero gap defects of a progression-free input. -/
theorem two_site_budget {A : Finset ℕ} {N : ℕ} (hn : 3≤N) (hs : A⊆range N)
    (free : ThreeAPFree (A:Set ℕ)) :
    N.choose 2 * (A.card-rothNumberNat (N-2)) ≤ (N-1)*A.card +
      ∑ p∈ordered A,twoDeleteWeight N (p.2.1-p.1) (p.2.2-p.2.1) :=
  two_site_from_coefficients (fun inc m => binomial_bound inc m) hn hs free

end RothThinning
