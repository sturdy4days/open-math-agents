import Compression
import FormalConjectures.ErdosProblems.«142»
import Mathlib.Data.Nat.Dist
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Weighted midpoint obstructions from closing interval gaps

Summing over all cuts bounds the total defect from the shorter gaps of
near-progressions in a 3-AP-free set. For a fixed middle point one needs
only the largest shorter gap of each orientation.

The `Compression` dependency is Connor Anderson's published one-cut lemma,
identified and linked in the accompanying GapBudget.md.
-/

namespace RothGapCounts

open Finset Erdos142Compression

abbrev Triple := ℕ × ℕ × ℕ

/-- Number of cut positions at which the ordered triple can become a progression. -/
def span (h : ℕ) (p : Triple) : ℕ :=
  let (x,y,z) := p
  if x<y ∧ y<z then
    if x+z+h=y+y then y-x-h else if x+z=y+y+h then z-y-h else 0
  else 0

private instance blockDec (c h x y z : ℕ) : Decidable (Blocks c h x y z) := by
  unfold Blocks
  infer_instance

private theorem triple_cuts {N h x y z : ℕ} (hp : 0<h) (hN : h≤N) (hz : z<N) :
    ((range (N-h+1)).filter (fun c => Blocks c h x y z)).card
        = span h (x,y,z) := by
  simp only [Blocks,span]
  split_ifs with ord neg pos
  · have sets : (range (N-h+1)).filter (fun c =>
        x<y ∧ y<z ∧ ((x<c ∧ c+h≤y ∧ x+z+h=y+y) ∨ (y<c ∧ c+h≤z ∧ x+z=y+y+h))) =
        Ico (x+1) (y+1-h) := by
      ext c
      simp only [mem_filter,mem_range,mem_Ico]
      omega
    rw [sets,Nat.card_Ico]; omega
  · have sets : (range (N-h+1)).filter (fun c =>
        x<y ∧ y<z ∧ ((x<c ∧ c+h≤y ∧ x+z+h=y+y) ∨ (y<c ∧ c+h≤z ∧ x+z=y+y+h))) =
        Ico (y+1) (z+1-h) := by
      ext c
      simp only [mem_filter,mem_range,mem_Ico]
      omega
    rw [sets,Nat.card_Ico]; omega
  all_goals
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro c hc
    have hx := (mem_filter.mp hc).2
    omega

theorem point_cuts (N h x : ℕ) :
    ((range (N-h+1)).filter (fun c => c≤x ∧ x<c+h)).card ≤ h := by
  have sub : (range (N-h+1)).filter (fun c => c≤x ∧ x<c+h) ⊆ Ico (x+1-h) (x+1) := by
    intro c hc
    simp only [mem_filter,mem_range,mem_Ico] at *
    omega
  apply (card_le_card sub).trans
  rw [Nat.card_Ico]; omega

private def triples (A : Finset ℕ) := A ×ˢ (A ×ˢ A)

private def blocked (A : Finset ℕ) (c h : ℕ) : Finset Triple := by
  exact (triples A).filter (fun p => Blocks c h p.1 p.2.1 p.2.2)

private def removed (A : Finset ℕ) (c h : ℕ) := A.filter (fun x => c≤x ∧ x<c+h)

/-- At one cut, delete the occupied gap and the middle points of all crossing defects. -/
theorem one_cut {A : Finset ℕ} {N c h : ℕ} (hs : A⊆range N) (hend : c+h≤N)
    (free : ThreeAPFree (A:Set ℕ)) :
    A.card-rothNumberNat (N-h) ≤ (removed A c h).card + (blocked A c h).card := by
  let centers := (blocked A c h).image (fun p => p.2.1)
  let drop := removed A c h ∪ centers
  have bound := compression_bound (T:=drop) hs hend free (by
    intro x hx
    obtain ⟨hA,hd⟩ := mem_sdiff.mp hx
    by_contra! inside
    exact hd (mem_union_left _ (mem_filter.mpr ⟨hA,by omega⟩))) (by
    intro x hx y hy z hz block
    have key : (x,y,z) ∈ blocked A c h := by
      simp only [blocked,triples,mem_filter,mem_product]
      exact ⟨⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hy).1,(mem_sdiff.mp hz).1⟩,block⟩
    exact (mem_sdiff.mp hy).2 (mem_union_right _ (mem_image.mpr ⟨(x,y,z),key,rfl⟩)))
  have c1 : drop.card ≤ (removed A c h).card + centers.card := card_union_le _ _
  have c2 : centers.card ≤ (blocked A c h).card := card_image_le
  omega

theorem sum_card_flip {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (rel : α → β → Prop) [DecidableRel rel] :
    (∑ a∈s,(t.filter (rel a)).card) = ∑ b∈t,(s.filter (fun a => rel a b)).card := by
  simp only [card_filter]
  exact sum_comm

/-- Summing all cuts gives an explicit weighted count of signed midpoint defects. -/
theorem weighted_defects {A : Finset ℕ} {N h : ℕ} (hp : 0<h) (hN : h≤N)
    (hs : A⊆range N) (free : ThreeAPFree (A:Set ℕ)) :
    (N-h+1)*(A.card-rothNumberNat (N-h)) ≤
      h*A.card + ∑ p∈A ×ˢ (A ×ˢ A),span h p := by
  let cuts := range (N-h+1)
  have localbound : ∀ c∈cuts, A.card-rothNumberNat (N-h) ≤ (removed A c h).card + (blocked A c h).card := by
    intro c hc
    exact one_cut hs (by have := mem_range.mp hc; omega) free
  have tot := sum_le_sum localbound
  simp only [sum_const,smul_eq_mul,sum_add_distrib] at tot
  have occ : ∑ c∈cuts,(removed A c h).card ≤ h*A.card := by
    unfold removed
    rw [sum_card_flip]
    simpa [Nat.mul_comm] using sum_le_sum (s:=A) (fun x _ => point_cuts N h x)
  have hits : (∑ c∈cuts,(blocked A c h).card) = ∑ p∈triples A,span h p := by
    unfold blocked
    rw [sum_card_flip]
    apply sum_congr rfl
    rintro ⟨x,y,z⟩ hxyz
    have hz := mem_range.mp (hs (mem_product.mp (mem_product.mp hxyz).2).2)
    simpa only [cuts] using triple_cuts (x:=x) (y:=y) hp hN hz
  rw [hits] at tot
  simpa [cuts,triples] using tot.trans (Nat.add_le_add_right occ _)

/-- Increasing triples whose two consecutive gaps differ by exactly h. -/
def nearTriples (A : Finset ℕ) (h : ℕ) : Finset Triple :=
  (A ×ˢ (A ×ˢ A)).filter (fun p => p.1<p.2.1 ∧ p.2.1<p.2.2 ∧ Nat.dist (p.2.1-p.1) (p.2.2-p.2.1)=h)

/-- The number of admissible cuts for a defect is exactly its shorter gap. -/
theorem span_as_min (h x y z : ℕ) :
    span h (x,y,z) = if x<y ∧ y<z ∧ Nat.dist (y-x) (z-y)=h then min (y-x) (z-y) else 0 := by
  simp only [span]
  split_ifs <;> simp only [Nat.dist] at * <;> omega

/-- Weighted lower bound using just the increasing, nearly arithmetic triples. -/
theorem short_gap_bound {A : Finset ℕ} {N h : ℕ} (hp : 0<h) (hN : h≤N)
    (hs : A⊆range N) (free : ThreeAPFree (A:Set ℕ)) :
    (N-h+1)*(A.card-rothNumberNat (N-h)) ≤ h*A.card +
      ∑ p∈nearTriples A h,min (p.2.1-p.1) (p.2.2-p.2.1) := by
  have eq : (∑ p∈A ×ˢ (A ×ˢ A),span h p) =
      ∑ p∈nearTriples A h,min (p.2.1-p.1) (p.2.2-p.2.1) := by
    rw [nearTriples,sum_filter]
    apply sum_congr rfl
    rintro ⟨x,y,z⟩ _
    exact span_as_min h x y z
  exact eq ▸ weighted_defects hp hN hs free

/-- Each defect has shorter gap at most half the available span after removing h. -/
theorem defect_count_bound {A : Finset ℕ} {N h : ℕ} (hp : 0<h) (hN : h≤N)
    (hs : A⊆range N) (free : ThreeAPFree (A:Set ℕ)) :
    (N-h+1)*(A.card-rothNumberNat (N-h)) ≤
      h*A.card + (nearTriples A h).card*((N-1-h)/2) := by
  apply (short_gap_bound hp hN hs free).trans
  apply Nat.add_le_add_left
  have one : ∀ p∈nearTriples A h,min (p.2.1-p.1) (p.2.2-p.2.1) ≤ (N-1-h)/2 := by
    rintro ⟨x,y,z⟩ hp
    obtain ⟨inside,ord⟩ := mem_filter.mp hp
    have hz := mem_range.mp (hs (mem_product.mp (mem_product.mp inside).2).2)
    change z<N at hz
    change x<y ∧ y<z ∧ Nat.dist (y-x) (z-y)=h at ord
    simp only [Nat.dist] at ord
    change min (y-x) (z-y) ≤ _
    omega
  simpa using sum_le_sum one

/-- At every increase of the interval Roth number, every extremal set has
signed unit defects whose shorter gaps sum to at least N−|A|. -/
theorem record_defects {A : Finset ℕ} {N : ℕ} (nPos : 0<N)
    (hs : A⊆range N) (free : ThreeAPFree (A:Set ℕ)) (record : rothNumberNat (N-1)<A.card) :
    N-A.card ≤ ∑ p∈nearTriples A 1,min (p.2.1-p.1) (p.2.2-p.2.1) := by
  have h := short_gap_bound (A:=A) (by decide : 0<1) nPos hs free
  have d : 1≤A.card-rothNumberNat (N-1) := by omega
  have before := Nat.mul_le_mul_left N d
  rw [show N-1+1=N by omega,one_mul] at h
  rw [Nat.mul_one] at before
  omega

end RothGapCounts

namespace RothGapCounts

open Finset Erdos142Compression

/-- The largest shorter gap among near-progressions with midpoint y and
a longer gap on the left (or, when left is false, on the right). -/
def midpointCap (A : Finset ℕ) (h y : ℕ) (left : Bool) : ℕ :=
  (A ×ˢ A).sup (fun p =>
    if p.1<y ∧ y<p.2 ∧ (if left then p.1+p.2+h=y+y else p.1+p.2=y+y+h)
    then min (y-p.1) (p.2-y) else 0)

private def nearCenter (A : Finset ℕ) (c h y : ℕ) : Prop :=
  ∃ x∈A, ∃ z∈A, Blocks c h x y z

private theorem centers_one {A : Finset ℕ} {N c h : ℕ} (hs : A⊆range N) (hend : c+h≤N)
    (free : ThreeAPFree (A:Set ℕ)) :
    A.card-rothNumberNat (N-h) ≤ (A.filter (fun x => c≤x ∧ x<c+h)).card +
      (@Finset.filter _ (nearCenter A c h) (Classical.decPred _) A).card := by
  classical
  let X := A.filter (fun x => c≤x ∧ x<c+h)
  let Y := A.filter (nearCenter A c h)
  let drop := X ∪ Y
  have bound := compression_bound (T:=drop) hs hend free (by
    intro x hx
    obtain ⟨hA,hd⟩ := mem_sdiff.mp hx
    by_contra! inside
    exact hd (mem_union_left _ (mem_filter.mpr ⟨hA,by omega⟩))) (by
    intro x hx y hy z hz block
    have key : y∈Y := mem_filter.mpr ⟨(mem_sdiff.mp hy).1,x,(mem_sdiff.mp hx).1,z,(mem_sdiff.mp hz).1,block⟩
    exact (mem_sdiff.mp hy).2 (mem_union_right _ key))
  have size : drop.card ≤ X.card+Y.card := card_union_le _ _
  change _ ≤ X.card+Y.card
  omega

/-- For each midpoint and orientation, all compatible cuts lie in a single
interval whose length is bounded by the largest shorter gap in that orientation. -/
private theorem center_budget (A : Finset ℕ) (N h y : ℕ) :
    (@Finset.filter _ (fun c => nearCenter A c h y) (Classical.decPred _) (range (N-h+1))).card ≤
    midpointCap A h y true + midpointCap A h y false := by
  classical
  let L := midpointCap A h y true
  let R := midpointCap A h y false
  let left := Ico (y+1-h-L) (y+1-h)
  let right := Ico (y+1) (y+1+R)
  have sub : (range (N-h+1)).filter (fun c => nearCenter A c h y) ⊆ left∪right := by
    intro c hc
    obtain ⟨x,hx,z,hz,hxy,hyz,alt⟩ := (mem_filter.mp hc).2
    have pair : (x,z)∈A ×ˢ A := mem_product.mpr ⟨hx,hz⟩
    rcases alt with ⟨a,b,d⟩ | ⟨a,b,d⟩
    · have cap : min (y-x) (z-y)≤L := by
        have g := Finset.le_sup (f:=fun p : ℕ × ℕ => if p.1<y ∧ y<p.2 ∧
          (if true then p.1+p.2+h=y+y else p.1+p.2=y+y+h) then min (y-p.1) (p.2-y) else 0) pair
        simpa only [if_true,if_pos (And.intro hxy (And.intro hyz d)),L,midpointCap] using g
      exact mem_union_left _ (mem_Ico.mpr ⟨by omega,by omega⟩)
    · have cap : min (y-x) (z-y)≤R := by
        have g := Finset.le_sup (f:=fun p : ℕ × ℕ => if p.1<y ∧ y<p.2 ∧
          (if false then p.1+p.2+h=y+y else p.1+p.2=y+y+h) then min (y-p.1) (p.2-y) else 0) pair
        simpa [R,midpointCap,hxy,hyz,d] using g
      exact mem_union_right _ (mem_Ico.mpr ⟨by omega,by omega⟩)
  have bound := (card_le_card sub).trans (card_union_le left right)
  have l : left.card≤L := by dsimp [left]; rw [Nat.card_Ico]; omega
  have r : right.card≤R := by dsimp [right]; rw [Nat.card_Ico]; omega
  exact bound.trans (Nat.add_le_add l r)

/-- Double counting middle points gives a bound in which overlapping
obstructions with the same midpoint and orientation count only once. -/
theorem midpoint_budget {A : Finset ℕ} {N h : ℕ} (hN : h≤N)
    (hs : A⊆range N) (free : ThreeAPFree (A:Set ℕ)) :
    (N-h+1)*(A.card-rothNumberNat (N-h)) ≤
      h*A.card + ∑ y∈A,(midpointCap A h y true + midpointCap A h y false) := by
  classical
  let cuts := range (N-h+1)
  have loc : ∀ c∈cuts, A.card-rothNumberNat (N-h) ≤
      (A.filter (fun x => c≤x ∧ x<c+h)).card + (A.filter (nearCenter A c h)).card := by
    intro c hc
    exact centers_one hs (by have := mem_range.mp hc; omega) free
  have all := sum_le_sum loc
  simp only [sum_const,smul_eq_mul,sum_add_distrib] at all
  have inside : ∑ c∈cuts,(A.filter (fun x => c≤x ∧ x<c+h)).card ≤ h*A.card := by
    rw [sum_card_flip]
    simpa [Nat.mul_comm] using sum_le_sum (s:=A) (fun x _ => point_cuts N h x)
  have centers : (∑ c∈cuts,(A.filter (nearCenter A c h)).card) ≤
      ∑ y∈A,(midpointCap A h y true + midpointCap A h y false) := by
    rw [sum_card_flip]
    exact sum_le_sum (fun y _ => center_budget A N h y)
  simpa [cuts] using all.trans (Nat.add_le_add inside centers)

theorem record_midpoints {A : Finset ℕ} {N : ℕ} (nPos : 0<N)
    (hs : A⊆range N) (free : ThreeAPFree (A:Set ℕ)) (record : rothNumberNat (N-1)<A.card) :
    N-A.card ≤ ∑ y∈A,(midpointCap A 1 y true + midpointCap A 1 y false) := by
  have h := midpoint_budget (A:=A) (h:=1) nPos hs free
  have before := Nat.mul_le_mul_left N (by omega : 1≤A.card-rothNumberNat (N-1))
  rw [show N-1+1=N by omega,one_mul] at h
  rw [Nat.mul_one] at before
  omega

end RothGapCounts

namespace RothGapCounts
open Finset

private theorem upper8 : rothNumberNat 8 ≤ 4 := by
  have finite : ∀ A∈(range 8).powerset,
      (∀ x∈A, ∀ y∈A, ∀ z∈A, x+z=y+y → x=y) → A.card≤4 := by decide +kernel
  obtain ⟨A,sub,card,free⟩ := rothNumberNat_spec 8
  rw [←card]
  exact finite A (mem_powerset.mpr sub) (fun _ hx _ hy _ hz eq => free hx hy hz eq)

/-- A nine-position example attains equality in the record bound. -/
theorem sharp_at_nine : let A : Finset ℕ := {0,1,3,7,8}
    A⊆range 9 ∧ ThreeAPFree (A:Set ℕ) ∧ rothNumberNat 8<A.card ∧
    (∑ y∈A,(midpointCap A 1 y true + midpointCap A 1 y false)) = 9-A.card := by
  dsimp only
  refine ⟨by decide +kernel,?_,?_,by decide +kernel⟩
  · have h : ∀ x∈({0,1,3,7,8}:Finset ℕ), ∀ y∈({0,1,3,7,8}:Finset ℕ),
        ∀ z∈({0,1,3,7,8}:Finset ℕ),x+z=y+y → x=y := by decide +kernel
    intro a ha b hb c hc eq
    exact h a ha b hb c hc eq
  · have small := upper8
    have card : ({0,1,3,7,8}:Finset ℕ).card=5 := by decide
    omega

/-- The example realizes an actual increase of the maximum from four to five. -/
theorem record_at_nine : rothNumberNat 8=4 ∧ rothNumberNat 9=5 := by
  have r := sharp_at_nine
  dsimp only at r
  let A : Finset ℕ := {0,1,3,7,8}
  have card : A.card=5 := by decide
  have lower : 5≤rothNumberNat 9 :=
    ThreeAPFree.le_rothNumberNat A r.2.1 (fun x hx => mem_range.mp (r.1 hx)) card
  have sum : rothNumberNat 9≤rothNumberNat 8+rothNumberNat 1 := rothNumberNat_add_le 8 1
  have one := rothNumberNat_le 1
  have eight := upper8
  omega

end RothGapCounts

namespace RothGapCounts

open Finset

/-- One direction of the interval bridge from desk note 175343. A
three-term progression in the registered model has the same midpoint equation. -/
private theorem roth_le_registered (N : ℕ) : rothNumberNat N ≤ Erdos142.r 3 N := by
  have interval : Icc 1 N=Ico 1 (N+1) := by ext x; simp only [mem_Icc,mem_Ico]; omega
  have number : rothNumberNat N=addRothNumber (Icc 1 N) := by
    rw [interval,addRothNumber_Ico]; simp
  obtain ⟨A,sub,card,free⟩ := addRothNumber_spec (Icc 1 N)
  rw [number,←card]
  apply le_csSup (a:=A.card)
  · refine ⟨(Icc 1 N).card,?_⟩
    rintro k ⟨B,sub,_,rfl⟩
    exact card_le_card sub
  · refine ⟨A,sub,?_,rfl⟩
    intro T inc
    rintro ⟨a,d,sz,rows⟩
    have member {i : ℕ} (hi : i<3) : a+i*d∈T := by
      rw [rows]
      exact ⟨i,by exact_mod_cast hi,by simp⟩
    have forced : a+0*d=a+1*d :=
      free (inc (member (by decide))) (inc (member (by decide))) (inc (member (i:=2) (by decide))) (by ring)
    have zero : d=0 := by omega
    subst d
    have single : T={a} := by
      rw [rows]
      ext x
      simp only [Set.mem_ofPred_eq,Set.mem_singleton_iff,smul_zero,add_zero,exists_prop]
      exact ⟨fun ⟨_,_,h⟩ => h.symm,fun h => ⟨0,by norm_num,h.symm⟩⟩
    rw [single] at sz
    simp at sz

/-- The midpoint budget directly in the notation of the registered Erdős problem. -/
theorem registered_budget {A : Finset ℕ} {N h : ℕ} (hN : h≤N)
    (hs : A⊆range N) (free : ThreeAPFree (A:Set ℕ)) :
    (N-h+1)*(A.card-Erdos142.r 3 (N-h)) ≤ h*A.card +
      ∑ y∈A,(midpointCap A h y true + midpointCap A h y false) := by
  apply le_trans _ (midpoint_budget hN hs free)
  exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (roth_le_registered _) _)

end RothGapCounts
