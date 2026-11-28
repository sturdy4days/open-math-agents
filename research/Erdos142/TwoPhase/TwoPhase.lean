import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Two-phase digit alphabets for three-term-progression-free sets

A finite test of both orientations of two adjacent input blocks characterizes
universal two-phase codes. The average of the two packed cardinalities gives
a lower bound for Mathlib's Roth number. A residue-splitting lemma transfers
any capacity upper bound at radix b to all multiples of b.

The alternating-alphabet construction and its radix-6 and radix-15 examples
are due to hrishikeshio (Left to Solve notes 174991, 175073). Deldor14
developed the more general periodic-substitution framework. This file gives
the adjacent-block equivalence, the multiple-radix obstruction, and seven
explicit digit inequalities. See the accompanying note for the optimal
radix-23 and radix-24 calculations and their separate SAT certificates.
-/

namespace RothPhases

def digits (D E : Set ℕ) (p i : ℕ) : Set ℕ :=
  if (p+i)%2=0 then D else E

def packed (b p : ℕ) (D E A : Set ℕ) : Set ℕ :=
  {v | ∃ i∈A, ∃ a∈digits D E p i, v=b*i+a}

def adjacent (b : ℕ) (D E : Set ℕ) : Set ℕ :=
  D ∪ ((fun c => b+c) '' E)

def universal (b : ℕ) (D E : Set ℕ) : Prop :=
  ∀ A : Set ℕ, ThreeAPFree A → ∀ p : ℕ, ThreeAPFree (packed b p D E A)

def carryFree (b : ℕ) (D E : Set ℕ) : Prop :=
  ∀ a∈D, ∀ c∈E, ∀ d∈D∪E, a+c+b≠d+d ∧ a+c≠d+d+b

private theorem adjacent_carry {b : ℕ} {D E : Set ℕ}
    (width : ∀ x ∈ D∪E, x<b)
    (de : ThreeAPFree (adjacent b D E)) (ed : ThreeAPFree (adjacent b E D)) :
    carryFree b D E := by
  intro a ha c hc d hd
  have aw := width a (Or.inl ha)
  have cw := width c (Or.inr hc)
  have dw := width d hd
  have ac : b+c ∈ adjacent b D E := Or.inr ⟨c,hc,rfl⟩
  have ca : b+a ∈ adjacent b E D := Or.inr ⟨a,ha,rfl⟩
  constructor
  · intro carry
    rcases hd with hd | hd
    · have eq := de ac (Or.inl hd) (Or.inl ha) (by omega)
      omega
    · have eq := ed ca (Or.inl hd) (Or.inl hc) (by omega)
      omega
  · intro carry
    rcases hd with hd | hd
    · have mid : b+d ∈ adjacent b E D := Or.inr ⟨d,hd,rfl⟩
      have eq := ed (Or.inl hc) mid ca (by omega)
      omega
    · have mid : b+d ∈ adjacent b D E := Or.inr ⟨d,hd,rfl⟩
      have eq := de (Or.inl ha) mid ac (by omega)
      omega

private theorem high_imbalance {b i j k a d c : ℕ} (aw : a<b) (dw : d<b) (cw : c<b)
    (eq : b*i+a+(b*k+c) = b*j+d+(b*j+d)) :
    (i+k=j+j ∧ a+c=d+d) ∨
      (i%2≠k%2 ∧ (a+c+b=d+d ∨ a+c=d+d+b)) := by
  have meq : b*(i+k)+(a+c)=b*(j+j)+(d+d) := by nlinarith only [eq]
  have up : i+k ≤ j+j+1 := by
    by_contra! bad
    have h := Nat.mul_le_mul_left b (show j+j+2 ≤ i+k by omega)
    rw [Nat.mul_add] at h
    omega
  have low : j+j ≤ i+k+1 := by
    by_contra! bad
    have h := Nat.mul_le_mul_left b (show i+k+2 ≤ j+j by omega)
    rw [Nat.mul_add] at h
    omega
  rcases lt_trichotomy (i+k) (j+j) with lo | same | hi
  · right; refine ⟨by omega,Or.inr ?_⟩
    rw [show j+j=(i+k)+1 by omega,Nat.mul_succ] at meq
    omega
  · left; rw [same] at meq; exact ⟨same,by omega⟩
  · right; refine ⟨by omega,Or.inl ?_⟩
    rw [show i+k=(j+j)+1 by omega,Nat.mul_succ] at meq
    omega

theorem universal_of_carry {b : ℕ} {D E : Set ℕ} (width : ∀ x ∈ D∪E, x<b)
    (hD : ThreeAPFree D) (hE : ThreeAPFree E) (carry : carryFree b D E) : universal b D E := by
  intro A hA p x hx y hy z hz eq
  obtain ⟨i,hi,a,ha,rfl⟩ := hx
  obtain ⟨j,hj,d,hd,rfl⟩ := hy
  obtain ⟨k,hk,c,hc,rfl⟩ := hz
  have digit_sub (i : ℕ) : digits D E p i ⊆ D∪E := by
    unfold digits
    split <;> simp
  rcases high_imbalance (width _ (digit_sub _ ha)) (width _ (digit_sub _ hd))
    (width _ (digit_sub _ hc)) eq with ⟨high,low⟩ | ⟨diff,bad⟩
  · have ij := hA hi hj hk high
    have kj : k=j := by omega
    subst i; subst k
    unfold digits at ha hd hc
    split at ha <;> rename_i side
    · simp only [if_pos side] at hd hc
      rw [hD ha hd hc low]
    · simp only [if_neg side] at hd hc
      rw [hE ha hd hc low]
  · have mid := digit_sub _ hd
    by_cases ev : (p+i)%2=0
    · have other : (p+k)%2≠0 := by omega
      simp only [digits,if_pos ev] at ha
      simp only [digits,if_neg other] at hc
      have no := carry a ha c hc d mid
      omega
    · have other : (p+k)%2=0 := by omega
      simp only [digits,if_neg ev] at ha
      simp only [digits,if_pos other] at hc
      have no := carry c hc a ha d mid
      omega

private theorem packed_adjacent (b p : ℕ) (D E : Set ℕ) :
    packed b p D E {0,1} = adjacent b (digits D E p 0) (digits D E p 1) := by
  ext x
  constructor
  · rintro ⟨i,hi,a,ha,rfl⟩
    rcases hi with eq | eq
    · subst i
      rw [Nat.mul_zero,Nat.zero_add]
      exact Or.inl ha
    · change i=1 at eq
      subst i
      rw [Nat.mul_one]
      exact Or.inr ⟨a,ha,rfl⟩
  · rintro (h | ⟨c,hc,rfl⟩)
    · exact ⟨0,Or.inl rfl,x,h,by simp⟩
    · exact ⟨1,Or.inr rfl,c,hc,by simp⟩

/-- Two adjacent input blocks, in both orientations, test all progression-free inputs. -/
theorem universal_iff_adjacent {b : ℕ} {D E : Set ℕ} (width : ∀ x ∈ D∪E, x<b) :
    universal b D E ↔ ThreeAPFree (adjacent b D E) ∧ ThreeAPFree (adjacent b E D) := by
  constructor
  · intro all
    have tiny : ThreeAPFree ({0,1}:Set ℕ) := by
      rintro a (h|h) d (i|i) c (j|j) eq <;>
        simp_all only [Set.mem_singleton_iff] <;> omega
    have dir := all _ tiny 0
    have rev := all _ tiny 1
    rw [packed_adjacent] at dir rev
    simpa [digits] using And.intro dir rev
  · rintro ⟨de,ed⟩
    exact universal_of_carry width (de.mono (fun _ ha => Or.inl ha))
      (ed.mono (fun _ ha => Or.inl ha)) (adjacent_carry width de ed)

end RothPhases

namespace RothPhases
open Finset

private def Fdigits (D E : Finset ℕ) (p i : ℕ) : Finset ℕ :=
  if (p+i)%2=0 then D else E

private theorem card_packed_le {b w n : ℕ} {D E : Finset ℕ}
    (bound : ∀ x ∈ D ∪ E, x < w) (wb : w ≤ b)
    (free : universal b (D:Set ℕ) (E:Set ℕ)) {A : Finset ℕ}
    (small : A ⊆ range n) (hA : ThreeAPFree (A:Set ℕ)) (p : ℕ) :
    ∑ i ∈ A, (Fdigits D E p i).card ≤ rothNumberNat (b*(n-1)+w) := by
  let encode (x : Σ _ : ℕ, ℕ) := b*x.1+x.2
  let V := A.sigma (Fdigits D E p)
  let S := V.image encode
  have low {i a : ℕ} (ha : a∈Fdigits D E p i) : a<w := by
    apply bound
    unfold Fdigits at ha
    split at ha
    · exact mem_union_left _ ha
    · exact mem_union_right _ ha
  have digits_ok {i a : ℕ} (ha : a ∈ Fdigits D E p i) : a ∈ digits (D:Set ℕ) E p i := by
    unfold Fdigits at ha
    unfold digits
    split at ha <;> rename_i h
    · rw [if_pos h]; exact ha
    · rw [if_neg h]; exact ha
  have sub : (S:Set ℕ) ⊆ packed b p D E A := by
    rintro _ hs
    obtain ⟨⟨i,a⟩,h,rfl⟩ := mem_image.mp hs
    obtain ⟨hi,ha⟩ := mem_sigma.mp h
    exact ⟨i,hi,a,digits_ok ha,rfl⟩
  have within : ∀ x∈S, x<b*(n-1)+w := by
    rintro _ hx
    obtain ⟨⟨i,a⟩,h,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,ha⟩ := mem_sigma.mp h
    have hin := mem_range.mp (small hi)
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left b (by omega)) (low ha)
  have inj : Set.InjOn encode (V:Set (Σ _:ℕ, ℕ)) := by
    rintro ⟨i,a⟩ ha ⟨j,c⟩ hc eq
    have a_lt := (low (mem_sigma.mp ha).2).trans_le wb
    have c_lt := (low (mem_sigma.mp hc).2).trans_le wb
    change b*i+a=b*j+c at eq
    have rem := congrArg (fun x : ℕ => x%b) eq
    change (b*i+a)%b=(b*j+c)%b at rem
    rw [Nat.mul_add_mod_self_left,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt a_lt,Nat.mod_eq_of_lt c_lt] at rem
    change a=c at rem
    subst c
    have ij := Nat.eq_of_mul_eq_mul_left (show 0<b by omega) (Nat.add_right_cancel eq)
    subst j
    rfl
  apply ((free _ hA p).mono sub).le_rothNumberNat S within
  rw [Finset.card_image_of_injOn inj, Finset.card_sigma]

/-- The average of the two opposite orientations realizes their average
digit count as a lower bound for the genuine Roth number. -/
theorem growth {b w : ℕ} {D E : Finset ℕ} (bound : ∀ x ∈ D ∪ E, x<w) (wb : w≤b)
    (de : ThreeAPFree (adjacent b (D:Set ℕ) E))
    (ed : ThreeAPFree (adjacent b (E:Set ℕ) D)) (n : ℕ) :
    (D.card+E.card)*rothNumberNat n ≤ 2*rothNumberNat (b*(n-1)+w) := by
  have free := (universal_iff_adjacent
    (D:=(D:Set ℕ)) (E:=(E:Set ℕ)) (fun x hx => (bound x (Finset.mem_union.mpr hx)).trans_le wb)).mpr ⟨de,ed⟩
  obtain ⟨A,small,size,hA⟩ := rothNumberNat_spec n
  have one := card_packed_le bound wb free small hA 0
  have two := card_packed_le bound wb free small hA 1
  have both := Nat.add_le_add one two
  rw [← Finset.sum_add_distrib] at both
  have phases (i : ℕ) : (Fdigits D E 0 i).card + (Fdigits D E 1 i).card = D.card+E.card := by
    simp only [Fdigits,Nat.zero_add]
    split_ifs <;> omega
  simp only [phases,sum_const,smul_eq_mul,size] at both
  nlinarith only [both]

end RothPhases

namespace RothPhases
open Finset

def pairCode (b : ℕ) (D E : Finset ℕ) := D ∪ E.image (b+·)

theorem pairCode_set (b : ℕ) (D E : Finset ℕ) :
    ((pairCode b D E : Finset ℕ) : Set ℕ) = adjacent b (D:Set ℕ) (E:Set ℕ) := by
  simp only [pairCode,adjacent,Finset.coe_union,Finset.coe_image]

theorem concrete_growth {b w : ℕ} (D E : Finset ℕ) (width : D ∪ E ⊆ range w)
    (wb : w≤b) (de : ThreeAPFree ((pairCode b D E : Finset ℕ):Set ℕ))
    (ed : ThreeAPFree ((pairCode b E D : Finset ℕ):Set ℕ)) (n : ℕ) :
    (D.card+E.card)*rothNumberNat n ≤ 2*rothNumberNat (b*(n-1)+w) := by
  rw [pairCode_set] at de ed
  exact growth (fun x hx => mem_range.mp (width hx)) wb de ed n

/-- Radix 13 with a final block of width 9. -/
theorem radix_13 (n : ℕ) :
    9*rothNumberNat n ≤ 2*rothNumberNat (13*(n-1)+9) := by
  let D : Finset ℕ := {0,1,4,6}
  let E : Finset ℕ := {0,1,5,6,8}
  have h := concrete_growth (b:=13) (w:=9) D E (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) n
  rwa [show D.card+E.card=9 by decide +kernel] at h

/-- Radix 17 with a final block of width 16. -/
theorem radix_17 (n : ℕ) :
    11*rothNumberNat n ≤ 2*rothNumberNat (17*(n-1)+16) := by
  let D : Finset ℕ := {0,1,5,6,8}
  let E : Finset ℕ := {0,1,4,6,10,15}
  have h := concrete_growth (b:=17) (w:=16) D E (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) n
  rwa [show D.card+E.card=11 by decide +kernel] at h

/-- Radix 18 with a final block of width 14. -/
theorem radix_18 (n : ℕ) :
    11*rothNumberNat n ≤ 2*rothNumberNat (18*(n-1)+14) := by
  let D : Finset ℕ := {0,4,6,9,10}
  let E : Finset ℕ := {3,5,6,10,11,13}
  have h := concrete_growth (b:=18) (w:=14) D E (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) n
  rwa [show D.card+E.card=11 by decide +kernel] at h

/-- Radix 20 with a final block of width 12. -/
theorem radix_20 (n : ℕ) :
    12*rothNumberNat n ≤ 2*rothNumberNat (20*(n-1)+12) := by
  let D : Finset ℕ := {0,2,3,7,8,10}
  let E : Finset ℕ := {1,3,4,8,9,11}
  have h := concrete_growth (b:=20) (w:=12) D E (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) n
  rwa [show D.card+E.card=12 by decide +kernel] at h

/-- Radix 22 with a final block of width 20. -/
theorem radix_22 (n : ℕ) :
    13*rothNumberNat n ≤ 2*rothNumberNat (22*(n-1)+20) := by
  let D : Finset ℕ := {0,1,4,6,9,10}
  let E : Finset ℕ := {1,2,4,8,9,11,19}
  have h := concrete_growth (b:=22) (w:=20) D E (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) n
  rwa [show D.card+E.card=13 by decide +kernel] at h

/-- Radix 23 with a final block of width 16. -/
theorem radix_23 (n : ℕ) :
    14*rothNumberNat n ≤ 2*rothNumberNat (23*(n-1)+16) := by
  let D : Finset ℕ := {0,4,6,9,10,13,15}
  let E : Finset ℕ := {0,2,5,6,9,11,15}
  have h := concrete_growth (b:=23) (w:=16) D E (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) n
  rwa [show D.card+E.card=14 by decide +kernel] at h

/-- Radix 24 with a final block of width 13. -/
theorem radix_24 (n : ℕ) :
    13*rothNumberNat n ≤ 2*rothNumberNat (24*(n-1)+13) := by
  let D : Finset ℕ := {0,2,3,8,9,11,12}
  let E : Finset ℕ := {1,3,4,8,10,11}
  have h := concrete_growth (b:=24) (w:=13) D E (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) n
  rwa [show D.card+E.card=13 by decide +kernel] at h

end RothPhases

namespace RothPhases
open Finset

/-- A proposed upper bound on the total number of digits in the two orientations. -/
def capacityBound (b K : ℕ) : Prop :=
  ∀ D E : Finset ℕ, D ∪ E ⊆ range b → universal b D E → D.card+E.card ≤ K

private def slice (b c r : ℕ) (D : Finset ℕ) := (range b).filter (fun i => c*i+r∈D)

private theorem slice_card {b c r : ℕ} {D : Finset ℕ} (hc : 0<c) (hr : r<c)
    (width : D ⊆ range (c*b)) :
    (slice b c r D).card = (D.filter (fun x => x%c=r)).card := by
  let g (i : ℕ) := c*i+r
  have eq : (slice b c r D).image g = D.filter (fun x => x%c=r) := by
    ext x
    constructor
    · rintro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp hi).2,by simp [g,Nat.mod_eq_of_lt hr]⟩
    · intro hx
      obtain ⟨hD,hrem⟩ := mem_filter.mp hx
      have fit := mem_range.mp (width hD)
      refine mem_image.mpr ⟨x/c,mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩,?_⟩
      · apply (Nat.div_lt_iff_lt_mul hc).mpr; simpa only [Nat.mul_comm] using fit
      · rwa [←hrem,Nat.div_add_mod]
      · dsimp [g]; rw [←hrem,Nat.div_add_mod]
  rw [←eq,Finset.card_image_of_injective]
  intro x y h
  exact Nat.eq_of_mul_eq_mul_left hc (Nat.add_right_cancel h)

private theorem slice_adjacent {b c r : ℕ} {D E : Finset ℕ} (hc : 0<c)
    (full : ThreeAPFree (adjacent (c*b) D E)) :
    ThreeAPFree (adjacent b (slice b c r D) (slice b c r E)) := by
  have maps {x : ℕ} (h : x ∈ adjacent b (slice b c r D) (slice b c r E)) :
      c*x+r ∈ adjacent (c*b) D E := by
    rcases h with h | ⟨i,hi,rfl⟩
    · exact Or.inl (Finset.mem_filter.mp h).2
    · exact Or.inr ⟨c*i+r,(Finset.mem_filter.mp hi).2,by ring⟩
  intro a ha x hx d hd eq
  have lift : c*a+r+(c*d+r) = c*x+r+(c*x+r) := by nlinarith only [congrArg (c*·) eq]
  exact Nat.eq_of_mul_eq_mul_left hc (Nat.add_right_cancel (full (maps ha) (maps hx) (maps hd) lift))

/-- Partitioning the digits by residue modulo c transfers any upper bound
at radix b to every multiple cb. -/
theorem capacityBound_multiple {b c K : ℕ} (hc : 0<c) (cap : capacityBound b K) :
    capacityBound (c*b) (c*K) := by
  intro D E width free
  obtain ⟨de,ed⟩ := (universal_iff_adjacent
    (D:=(D:Set ℕ)) (E:=(E:Set ℕ)) (fun x hx => mem_range.mp (width (mem_union.mpr hx)))).mp free
  have each (r : ℕ) (hr : r<c) :
      (D.filter (fun x => x%c=r)).card+(E.filter (fun x => x%c=r)).card ≤ K := by
    rw [←slice_card hc hr (Finset.Subset.trans (subset_union_left) width),
      ←slice_card hc hr (Finset.Subset.trans (subset_union_right) width)]
    have sw : slice b c r D ∪ slice b c r E ⊆ range b := by
      intro x hx
      rcases mem_union.mp hx with h | h <;> exact (mem_filter.mp h).1
    exact cap _ _ sw ((universal_iff_adjacent
      (D:=((slice b c r D : Finset ℕ):Set ℕ)) (E:=((slice b c r E : Finset ℕ):Set ℕ))
      (fun x hx => mem_range.mp (sw (mem_union.mpr hx)))).mpr
      ⟨slice_adjacent hc de,slice_adjacent hc ed⟩)
  have partition (S : Finset ℕ) : S.card = ∑ r ∈ range c, (S.filter (fun x => x%c=r)).card :=
    card_eq_sum_card_fiberwise (fun x _ => mem_range.mpr (Nat.mod_lt x hc))
  rw [partition D,partition E,←sum_add_distrib]
  simpa only [sum_const,card_range,smul_eq_mul] using
    (sum_le_sum (fun r hr => each r (mem_range.mp hr)))

end RothPhases
