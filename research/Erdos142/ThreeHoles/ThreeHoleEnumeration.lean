import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Set
import Mathlib.SetTheory.Cardinal.Finite

/-! # Three holes in the interval extremum for Erdős 142

Across `3*k ≤ N ≤ 4*k-4`, the three possible common differences are 1, 2 and 3.
The following characterizes every size-`N-3` progression-free set by its three
ordered missing positions. -/

namespace Erdos142ThreeHoles
open Finset

/-- The source definition of a nonconstant progression, unpacked by the OMA R3
reduction of Erdős 142 (mucoucah). -/
lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim


def retained (N x y z : ℕ) := Icc 1 N \ {x,y,z}

def Meets (k a d x : ℕ) := ∃ i < k, a + i*d = x

def Cover (k N x y z : ℕ) := ∀ a d : ℕ, 0 < a → 0 < d → a+(k-1)*d ≤ N →
  Meets k a d x ∨ Meets k a d y ∨ Meets k a d z

private lemma free_iff_cover {k N x y z : ℕ} (hk : 2 ≤ k) :
    ((retained N x y z : Finset ℕ) : Set ℕ).IsAPOfLengthFree k ↔ Cover k N x y z := by
  rw [apFree_iff (by omega)]
  constructor
  · intro hf a d ha hd hlast
    by_contra! miss
    apply hf
    refine ⟨a,d,hd, fun i hi => ?_⟩
    change a+i*d ∈ Icc 1 N \ {x,y,z}
    have le := Nat.mul_le_mul_right d (show i ≤ k-1 by omega)
    simp only [mem_sdiff, mem_Icc, mem_insert, mem_singleton]
    exact ⟨⟨by omega,by omega⟩,fun h => h.elim (fun h => miss.1 ⟨i,hi,h⟩)
      (fun h => h.elim (fun h => miss.2.1 ⟨i,hi,h⟩) (fun h => miss.2.2 ⟨i,hi,h⟩))⟩
  · rintro cover ⟨a,d,hd,ha⟩
    have mem (i : ℕ) (hi : i < k) := mem_sdiff.mp (ha i hi)
    have start := (mem_Icc.mp (mem 0 (by omega)).1).1
    simp only [zero_mul,add_zero] at start
    have last := (mem_Icc.mp (mem (k-1) (by omega)).1).2
    rcases cover a d start hd last with ⟨i,hi,h⟩ | ⟨i,hi,h⟩ | ⟨i,hi,h⟩ <;>
      simpa [h] using (mem i hi).2

private lemma meets_one {k a x : ℕ} : Meets k a 1 x ↔ a ≤ x ∧ x < a+k := by
  constructor
  · rintro ⟨i,hi,h⟩; omega
  · intro h; exact ⟨x-a,by omega,by omega⟩

private lemma meets_two {k a x : ℕ} : Meets k a 2 x ↔ a ≤ x ∧ x < a+2*k ∧ x%2=a%2 := by
  constructor
  · rintro ⟨i,hi,h⟩; omega
  · intro h; exact ⟨(x-a)/2,by omega,by omega⟩

private lemma meets_three {k a x : ℕ} : Meets k a 3 x ↔ a ≤ x ∧ x < a+3*k ∧ x%3=a%3 := by
  constructor
  · rintro ⟨i,hi,h⟩; omega
  · intro h; exact ⟨(x-a)/3,by omega,by omega⟩

def SmallGaps (k N x y z : ℕ) := x ≤ k ∧ y ≤ x+k ∧ z ≤ y+k ∧ N < z+k

def Residues (x y z : ℕ) := x%2 ≠ y%2 ∧ y%2 ≠ z%2 ∧
  x%3 ≠ y%3 ∧ y%3 ≠ z%3 ∧ x%3 ≠ z%3

private lemma gaps_of_cover {k N x y z : ℕ} (hxy : x < y) (hyz : y < z) (hz : z ≤ N)
    (hk : 2 ≤ k) (hN : 3*k ≤ N) (h : Cover k N x y z) : SmallGaps k N x y z := by
  have one (a : ℕ) (ha : 0<a) (hl : a+k ≤ N+1) := h a 1 ha (by decide) (by omega)
  simp only [meets_one] at one
  refine ⟨?_,?_,?_,?_⟩
  · have := one 1 (by decide) (by omega); omega
  · by_contra! large; have := one (x+1) (by omega) (by omega); omega
  · by_contra! large; have := one (y+1) (by omega) (by omega); omega
  · by_contra! large; have := one (z+1) (by omega) (by omega); omega

private lemma three_distinct : ∀ a b c : Fin 3,
    (a.val=1 ∨ b.val=1 ∨ c.val=1) → (a.val=2 ∨ b.val=2 ∨ c.val=2) →
    (a.val=0 ∨ b.val=0 ∨ c.val=0) → a.val≠b.val ∧ b.val≠c.val ∧ a.val≠c.val := by decide

private lemma third_residue : ∀ a b c i : Fin 3, a.val≠b.val → b.val≠c.val → a.val≠c.val →
    a.val≠i.val → b.val≠i.val → c.val=i.val := by decide

private def mod3 (x : ℕ) : Fin 3 := ⟨x%3,Nat.mod_lt _ (by decide)⟩

private lemma residues_of_cover {k N x y z : ℕ}
    (hk : 2 ≤ k) (hN : 3*k ≤ N) (g : SmallGaps k N x y z) (h : Cover k N x y z) :
    Residues x y z := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := g
  have two (a : ℕ) (ha : 0<a) (hl : a+2*k ≤ N+2) := h a 2 ha (by decide) (by omega)
  simp only [meets_two] at two
  have early (a : ℕ) (ha : 0<a) (hle : a≤2) : x%2=a%2 ∨ y%2=a%2 := by
    rcases two a ha (by omega) with hx | hy | hz
    · exact Or.inl hx.2.2
    · exact Or.inr hy.2.2
    · omega
  have late (a : ℕ) (ha : N-2*k<a) (hle : a≤N-2*k+2) : y%2=a%2 ∨ z%2=a%2 := by
    rcases two a (by omega) (by omega) with hx | hy | hz
    · omega
    · exact Or.inl hy.2.2
    · exact Or.inr hz.2.2
  have odd1 : x%2 ≠ y%2 := by
    have t1 := early 1 (by decide) (by decide)
    have t2 := early 2 (by decide) (by decide)
    omega
  have odd2 : y%2 ≠ z%2 := by
    have t1 := late (N-2*k+1) (by omega) (by omega)
    have t2 := late (N-2*k+2) (by omega) (by omega)
    omega
  have three (a : ℕ) (ha : 0<a) (hle : a≤3) := h a 3 ha (by decide) (by omega)
  simp only [meets_three] at three
  have covers (a : ℕ) (ha : 0<a) (hl : a≤3) : x%3=a%3 ∨ y%3=a%3 ∨ z%3=a%3 := by
    rcases three a ha hl with h | h | h
    · exact Or.inl h.2.2
    · exact Or.inr (Or.inl h.2.2)
    · exact Or.inr (Or.inr h.2.2)
  have t1 := covers 1 (by decide) (by decide)
  have t2 := covers 2 (by decide) (by decide)
  have t3 := covers 3 (by decide) (by decide)
  exact ⟨odd1,odd2,three_distinct (mod3 x) (mod3 y) (mod3 z) t1 t2 t3⟩

private lemma short_step {k N a d : ℕ} (hk : 2≤k) (hn : N+4≤4*k) (ha : 0<a)
    (hd : 0<d) (he : a+(k-1)*d≤N) : d=1 ∨ d=2 ∨ d=3 := by
  have small : d≤3 := by
    by_contra! large
    have := Nat.mul_le_mul_left (k-1) (show 4≤d by omega)
    omega
  omega

private lemma cover_one {k N a x y z : ℕ} (ha : 0<a) (hl : a+(k-1)*1≤N)
    (g : SmallGaps k N x y z) : Meets k a 1 x ∨ Meets k a 1 y ∨ Meets k a 1 z := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := g
  simp only [meets_one]; omega

private lemma cover_two {k N a x y z : ℕ} (ha : 0<a) (hl : a+(k-1)*2≤N)
    (hN : 3*k≤N) (g : SmallGaps k N x y z) (odd₁ : x%2≠y%2) (odd₂ : y%2≠z%2) :
    Meets k a 2 x ∨ Meets k a 2 y ∨ Meets k a 2 z := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := g
  by_cases hy : y%2=a%2
  · right; left; apply meets_two.mpr; clear odd₁ odd₂; exact ⟨by omega,by omega,hy⟩
  · have hx : x%2=a%2 := by omega
    have hz : z%2=a%2 := by omega
    clear odd₁ odd₂ hy
    by_cases hax : a≤x
    · exact Or.inl (meets_two.mpr ⟨hax,by omega,hx⟩)
    · exact Or.inr (Or.inr (meets_two.mpr ⟨by omega,by omega,hz⟩))

private lemma hit_three {k N a p : ℕ} (ha : 0<a) (hl : a+(k-1)*3≤N)
    (hp : N+1 ≤ p+3*k) (hp' : p≤3*k) (hr : p%3=a%3) : Meets k a 3 p := by
  exact meets_three.mpr ⟨by omega,by omega,hr⟩

private lemma cover_three {k N a x y z : ℕ} (ha : 0<a) (hl : a+(k-1)*3≤N)
    (g : SmallGaps k N x y z) (hr : Residues x y z) (hxy : x<y) (hyz : y<z) :
    Meets k a 3 x ∨ Meets k a 3 y ∨ Meets k a 3 z := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := g
  have hL : N+1 ≤ x+3*k := by omega
  have hU : z≤3*k := by omega
  obtain ⟨_,_,r₃,r₄,r₅⟩ := hr
  by_cases hx : x%3=a%3
  · exact Or.inl (hit_three ha hl hL (by omega) hx)
  by_cases hy : y%3=a%3
  · exact Or.inr (Or.inl (hit_three ha hl (by omega) (by omega) hy))
  have hz := third_residue (mod3 x) (mod3 y) (mod3 z) (mod3 a) r₃ r₄ r₅ hx hy
  exact Or.inr (Or.inr (hit_three ha hl (by omega) hU hz))

private lemma cover_of_conditions {k N x y z : ℕ} (hk : 2 ≤ k) (hN : 3*k ≤ N)
    (hmax : N+4 ≤ 4*k) (hxy : x<y) (hyz : y<z)
    (g : SmallGaps k N x y z) (r : Residues x y z) : Cover k N x y z := by
  intro a d ha hd hEnd
  rcases short_step hk hmax ha hd hEnd with rfl | rfl | rfl
  · exact cover_one ha hEnd g
  · exact cover_two ha hEnd hN g r.1 r.2.1
  · exact cover_three ha hEnd g r hxy hyz

/-- The three missing sites form four short gaps, alternate parity, and occupy
three distinct classes modulo three. These conditions are sufficient as well. -/
theorem classify {k N x y z : ℕ} (hk : 2 ≤ k) (hN : 3*k ≤ N) (hmax : N+4 ≤ 4*k)
    (hxy : x<y) (hyz : y<z) (hz : z≤N) :
    ((retained N x y z : Finset ℕ) : Set ℕ).IsAPOfLengthFree k ↔
      SmallGaps k N x y z ∧ Residues x y z := by
  rw [free_iff_cover hk]
  constructor
  · intro h
    have g := gaps_of_cover hxy hyz hz hk hN h
    exact ⟨g,residues_of_cover hk hN g h⟩
  · rintro ⟨g,r⟩; exact cover_of_conditions hk hN hmax hxy hyz g r

end Erdos142ThreeHoles

/-! # Enumerating the three-hole transversals

The slack is `s = 4*k-N`. Once the two successive gap deficits d and e
are fixed, every integer u with `u+d+e<s` is one translate of the same
pattern. The size of each class depends on k only through k modulo six.
-/
namespace Erdos142ThreeHoles
open Finset

private theorem residues_add {x g h : ℕ} :
    Residues x (x+g) (x+g+h) ↔
      (g%6=1 ∧ h%6=1) ∨ (g%6=5 ∧ h%6=5) := by
  let a := x%6; let b := g%6; let c := h%6
  have aa : a < 6 := Nat.mod_lt _ (by decide)
  have bb : b < 6 := Nat.mod_lt _ (by decide)
  have cc : c < 6 := Nat.mod_lt _ (by decide)
  have aux (i : ℕ) (j : ℕ) (hj : j ∣ 6) := Nat.mod_mod_of_dvd i hj
  have m2 : 2 ∣ 6 := by decide
  have m3 : 3 ∣ 6 := by decide
  have r2 : x%2=a%2 := (aux x 2 m2).symm
  have r3 : x%3=a%3 := (aux x 3 m3).symm
  have g2 : g%2=b%2 := (aux g 2 m2).symm
  have g3 : g%3=b%3 := (aux g 3 m3).symm
  have h2 : h%2=c%2 := (aux h 2 m2).symm
  have h3 : h%3=c%3 := (aux h 3 m3).symm
  change Residues x (x+g) (x+g+h) ↔ (b=1 ∧ c=1) ∨ (b=5 ∧ c=5)
  unfold Residues
  simp only [Nat.add_mod x g, Nat.add_mod (x+g) h, r2,r3,g2,g3,h2,h3]
  clear_value a b c
  interval_cases a <;> interval_cases b <;> interval_cases c <;> decide

/-- A free three-hole set has exactly the following unique normalized coordinates.
The parameters are the left offset and the two successive shortfalls from k. -/
theorem normalized {k N s u d e : ℕ} (hs : N+s=4*k) (hN : 3*k≤N) (h4 : 4≤s)
    (h : u+d+e<s) :
    ((retained N (k-u) (2*k-u-d) (3*k-u-d-e) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k ↔
      (d%6=(k+5)%6 ∧ e%6=(k+5)%6) ∨ (d%6=(k+1)%6 ∧ e%6=(k+1)%6) := by
  have hk : 2≤k := by omega
  have a : k-u+(k-d)=2*k-u-d := by omega
  have b : k-u+(k-d)+(k-e)=3*k-u-d-e := by omega
  rw [classify hk hN (by omega) (by omega) (by omega) (by omega)]
  have small : SmallGaps k N (k-u) (2*k-u-d) (3*k-u-d-e) := by
    unfold SmallGaps; omega
  rw [and_iff_right small,←b,←a,residues_add]
  omega

/-- The normalized variables exhaust every ordered triple satisfying the gap
conditions. The displayed inverse fixes all three parameters uniquely. -/
theorem coordinates {k N s x y z : ℕ} (hs : N+s=4*k) (hN : 3*k≤N)
    (hxy : x<y) (hyz : y<z) (small : SmallGaps k N x y z) :
    let u := k-x; let d := k-(y-x); let e := k-(z-y)
    u+d+e<s ∧ (k-u,2*k-u-d,3*k-u-d-e)=(x,y,z) := by
  obtain ⟨a,b,c,f⟩ := small
  dsimp; exact ⟨by omega,by simp only [Prod.mk.injEq]; omega⟩

/-- Twice the polynomial counting choices after fixing the sum of the two
quotients of the deficits by six. -/
theorem sum_weights (z : ℤ) (m : ℕ) :
    2 * (∑ j ∈ range m, ((j : ℤ)+1)*(z-6*j)) =
      (m : ℤ)*(m+1)*(z-4*(m-1)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ]; push_cast; linear_combination ih

end Erdos142ThreeHoles

/-! # Cardinality of each residue class of three-hole layouts -/
namespace Erdos142ThreeHoles
open Finset

/-- `j` is the sum of the two quotients by six. Its first summand and the
remaining additive offset are free choices with the indicated bounds. -/
abbrev Layout (z : ℕ) := (j : Fin ((z+5)/6)) × (Fin (j.val+1) × Fin (z-6*j.val))

def layouts (z : ℕ) := Fintype.card (Layout z)

theorem layouts_twice (z : ℕ) :
    let m : ℤ := ((z+5)/6 : ℕ)
    2*(layouts z : ℤ) = m*(m+1)*((z : ℤ)-4*(m-1)) := by
  let m := (z+5)/6
  have hcard : layouts z = ∑ j ∈ range m, (j+1)*(z-6*j) := by
    simp [layouts,Layout,m,Fin.sum_univ_eq_sum_range (fun j : ℕ => (j+1)*(z-6*j))]
  rw [hcard]
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  convert sum_weights (z : ℤ) m using 1
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [Nat.cast_sub (by have := mem_range.mp hj; dsimp [m] at this; omega)]
  push_cast
  rfl

private lemma pair_heq {a b n n' m m' : ℕ} (hn : n=n') (hm : m=m')
    (ha : a<n) (ha' : a<n') (hb : b<m) (hb' : b<m') :
    HEq ((⟨a,ha⟩ : Fin n), (⟨b,hb⟩ : Fin m)) ((⟨a,ha'⟩ : Fin n'), (⟨b,hb'⟩ : Fin m')) := by
  subst n'; subst m'; rfl

/-- One representation for every pair of nonnegative quotient variables and
nonnegative offset satisfying the single slack inequality, and conversely. -/
def quotientEquiv (z : ℕ) : Layout z ≃
    {p : ℕ × ℕ × ℕ // p.1+6*p.2.1+6*p.2.2<z} where
  toFun p := ⟨(p.2.2.val,p.2.1.val,p.1.val-p.2.1.val),by
    have h₁ := p.2.1.isLt; have h₂ := p.2.2.isLt; dsimp; omega⟩
  invFun p := ⟨⟨p.val.2.1+p.val.2.2,by have := p.property; omega⟩,
    ⟨⟨p.val.2.1,by dsimp; omega⟩,⟨p.val.1,by have := p.property; dsimp; omega⟩⟩⟩
  left_inv p := by
    rcases p with ⟨⟨j,hj⟩,⟨i,hi⟩,⟨u,hu⟩⟩
    dsimp at hi hu ⊢
    obtain ⟨v,hjv⟩ := Nat.exists_eq_add_of_le (show i≤j by omega)
    subst j
    simp
    apply pair_heq <;> omega
  right_inv p := by
    rcases p with ⟨⟨u,i,j⟩,hp⟩
    apply Subtype.ext
    simp

end Erdos142ThreeHoles

/-! # Exact test for three deletions to suffice in the four-block band -/
namespace Erdos142ThreeHoles
open Finset

/-- Exactly when three deletions can attain the ordinary block upper bound. -/
theorem attain_iff {k N s : ℕ} (hs : N+s=4*k) (hN : 3*k≤N) (h4 : 4≤s) :
    (∃ x y z : ℕ, 0<x ∧ x<y ∧ y<z ∧ z≤N ∧
      ((retained N x y z : Finset ℕ) : Set ℕ).IsAPOfLengthFree k) ↔
      2*((k+5)%6)<s ∨ 2*((k+1)%6)<s := by
  have hk : 2≤k := by omega
  constructor
  · rintro ⟨x,y,z,hx,hxy,hyz,hz,hfree⟩
    have g := ((classify hk hN (by omega) hxy hyz hz).mp hfree).1
    have co := coordinates hs hN hxy hyz g
    let u := k-x; let d := k-(y-x); let e := k-(z-y)
    change u+d+e<s ∧ (k-u,2*k-u-d,3*k-u-d-e)=(x,y,z) at co
    obtain ⟨hsl,hco⟩ := co
    obtain ⟨a,b,c⟩ := (show k-u=x ∧ 2*k-u-d=y ∧ 3*k-u-d-e=z by simpa using hco)
    rw [←a,←b,←c] at hfree
    rcases (normalized hs hN h4 hsl).mp hfree with h | h
    · left; omega
    · right; omega
  · intro h
    have feasible (t : ℕ) (ht : 2*t<s) (hr : t=(k+5)%6 ∨ t=(k+1)%6) :
        ∃ x y z : ℕ, 0<x ∧ x<y ∧ y<z ∧ z≤N ∧
          ((retained N x y z : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
      refine ⟨k-0,2*k-0-t,3*k-0-t-t,by omega,by omega,by omega,by omega,?_⟩
      apply (normalized hs hN h4 (u:=0) (d:=t) (e:=t) (by omega)).mpr
      rcases hr with rfl | rfl <;> simp
    exact h.elim (fun h => feasible _ h (Or.inl rfl)) (fun h => feasible _ h (Or.inr rfl))

end Erdos142ThreeHoles

/-! # Counting the ordered triples of actual omitted sites -/
namespace Erdos142ThreeHoles
open Finset

abbrev Triples := ℕ × ℕ × ℕ

def Class (s t : ℕ) : Set Triples := {p | p.1+p.2.1+p.2.2<s ∧ p.2.1%6=t ∧ p.2.2%6=t}

def Ordered (k N : ℕ) : Set Triples := {p | 0<p.1 ∧ p.1<p.2.1 ∧ p.2.1<p.2.2 ∧ p.2.2≤N ∧
  ((retained N p.1 p.2.1 p.2.2 : Finset ℕ) : Set ℕ).IsAPOfLengthFree k}

private def classEquiv (s t : ℕ) (ht : t<6) : Layout (s-2*t) ≃ Class s t :=
  (quotientEquiv (s-2*t)).trans {
    toFun := fun ⟨⟨u,i,j⟩,hp⟩ => ⟨(u,6*i+t,6*j+t),by
      change u+6*i+6*j<s-2*t at hp
      change u+(6*i+t)+(6*j+t)<s ∧ (6*i+t)%6=t ∧ (6*j+t)%6=t
      exact ⟨by omega,by omega,by omega⟩⟩
    invFun := fun ⟨⟨u,d,e⟩,hp⟩ => ⟨(u,d/6,e/6),by
      obtain ⟨h,a,b⟩ := hp
      change u+d+e<s at h; change d%6=t at a; change e%6=t at b
      change u+6*(d/6)+6*(e/6)<s-2*t; omega⟩
    left_inv := by
      rintro ⟨⟨u,i,j⟩,h⟩; apply Subtype.ext
      change (u,(6*i+t)/6,(6*j+t)/6)=(u,i,j)
      have dvd (n : ℕ) : (6*n+t)/6=n := by omega
      simp only [dvd]
    right_inv := by
      rintro ⟨⟨u,d,e⟩,h⟩; obtain ⟨_,a,b⟩ := h
      change d%6=t at a; change e%6=t at b
      apply Subtype.ext
      change (u,6*(d/6)+t,6*(e/6)+t)=(u,d,e)
      rw [show 6*(d/6)+t=d by omega,show 6*(e/6)+t=e by omega] }

private def actualEquiv {k N s : ℕ} (hs : N+s=4*k) (hN : 3*k≤N) (h4 : 4≤s) :
    (Class s ((k+5)%6) ∪ Class s ((k+1)%6) : Set Triples) ≃ Ordered k N where
  toFun := fun ⟨⟨u,d,e⟩,h⟩ => ⟨(k-u,2*k-u-d,3*k-u-d-e),by
    have hp : u+d+e<s ∧ ((d%6=(k+5)%6 ∧ e%6=(k+5)%6) ∨ (d%6=(k+1)%6 ∧ e%6=(k+1)%6)) :=
      and_or_left.mpr (show (u+d+e<s ∧ _) ∨ (u+d+e<s ∧ _) from h)
    change 0<k-u ∧ k-u<2*k-u-d ∧ 2*k-u-d<3*k-u-d-e ∧ 3*k-u-d-e≤N ∧ _
    exact ⟨by omega,by omega,by omega,by omega,(normalized hs hN h4 hp.1).mpr hp.2⟩⟩
  invFun := fun ⟨⟨x,y,z⟩,hp⟩ => ⟨(k-x,k-(y-x),k-(z-y)),by
    obtain ⟨hx,hxy,hyz,hz,hfree⟩ := hp
    change ((retained N x y z : Finset ℕ) : Set ℕ).IsAPOfLengthFree k at hfree
    change x<y at hxy; change y<z at hyz; change z≤N at hz
    have g := ((classify (by omega) hN (by omega) hxy hyz hz).mp hfree).1
    let u := k-x; let d := k-(y-x); let e := k-(z-y)
    have co := coordinates hs hN hxy hyz g
    change u+d+e<s ∧ (k-u,2*k-u-d,3*k-u-d-e)=(x,y,z) at co
    obtain ⟨hsmall,hco⟩ := co
    obtain ⟨a,b,c⟩ : k-u=x ∧ 2*k-u-d=y ∧ 3*k-u-d-e=z := by simpa using hco
    have hh := (normalized hs hN h4 hsmall).mp (by simpa [a,b,c] using hfree)
    exact show (u+d+e<s ∧ _) ∨ (u+d+e<s ∧ _) from and_or_left.mp ⟨hsmall,hh⟩⟩
  left_inv := by
    rintro ⟨⟨u,d,e⟩,h⟩
    have hl : u+d+e<s := h.elim (fun x => x.1) (fun x => x.1)
    apply Subtype.ext; dsimp; simp only [Prod.mk.injEq]; omega
  right_inv := by
    rintro ⟨⟨x,y,z⟩,hx,hxy,hyz,hz,hfree⟩
    have g := ((classify (by omega) hN (by omega) hxy hyz hz).mp hfree).1
    obtain ⟨_,h⟩ := coordinates hs hN hxy hyz g
    exact Subtype.ext h

/-- Exact number of admissible ordered hole triples, as a sum of two explicit
layout counts. Each summand has the closed evaluation in `layouts_twice`. -/
theorem count_actual {k N s : ℕ} (hs : N+s=4*k) (hN : 3*k≤N) (h4 : 4≤s) :
    Nat.card (Ordered k N) = layouts (s-2*((k+5)%6)) + layouts (s-2*((k+1)%6)) := by
  classical
  have dis : Disjoint (Class s ((k+5)%6)) (Class s ((k+1)%6)) := by
    refine Set.disjoint_left.mpr ?_
    intro p h₁ h₂
    have := h₁.2.1.symm.trans h₂.2.1
    omega
  let eq := (actualEquiv hs hN h4).symm.trans ((Equiv.Set.union dis).trans
    (Equiv.sumCongr (classEquiv s _ (by omega)).symm (classEquiv s _ (by omega)).symm))
  rw [Nat.card_congr eq, Nat.card_eq_fintype_card, Fintype.card_sum]
  rfl

end Erdos142ThreeHoles

/-! # The count as a cardinality of actual interval subsets -/
namespace Erdos142ThreeHoles
open Finset

def Subsets (k N : ℕ) : Set (Finset ℕ) := {S | S ⊆ Icc 1 N ∧ S.card=N-3 ∧
  (S : Set ℕ).IsAPOfLengthFree k}

private lemma sorted_holes {T : Finset ℕ} (h : T.card=3) :
    ∃ x y z, x<y ∧ y<z ∧ T={x,y,z} := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp h
  have eqn (x y z : ℕ) (p : x<y) (q : y<z) (hh : ({a,b,c}:Finset ℕ)={x,y,z}) :=
    (show ∃ x y z, x<y ∧ y<z ∧ ({a,b,c}:Finset ℕ)={x,y,z} from ⟨x,y,z,p,q,hh⟩)
  rcases lt_or_gt_of_ne hab with ab | ab <;> rcases lt_or_gt_of_ne hac with ac | ac <;>
    rcases lt_or_gt_of_ne hbc with bc | bc <;>
    first | omega | exact eqn a b c (by omega) (by omega) rfl
          | exact eqn a c b (by omega) (by omega) (by ext v; simp only [mem_insert, mem_singleton]; tauto)
          | exact eqn b a c (by omega) (by omega) (by ext v; simp only [mem_insert, mem_singleton]; tauto)
          | exact eqn b c a (by omega) (by omega) (by ext v; simp only [mem_insert, mem_singleton]; tauto)
          | exact eqn c a b (by omega) (by omega) (by ext v; simp only [mem_insert, mem_singleton]; tauto)
          | exact eqn c b a (by omega) (by omega) (by ext v; simp only [mem_insert, mem_singleton]; tauto)

private def forgetOrder (k N : ℕ) : Ordered k N → Subsets k N
  | ⟨⟨x,y,z⟩,hp⟩ => ⟨retained N x y z,by
    obtain ⟨hx,hxy,hyz,hz,hfree⟩ := hp
    change 0<x at hx; change x<y at hxy; change y<z at hyz; change z≤N at hz
    have sub : ({x,y,z}:Finset ℕ) ⊆ Icc 1 N := by
      intro i hi; simp only [mem_insert,mem_singleton] at hi; rw [mem_Icc]; omega
    refine ⟨sdiff_subset,?_,hfree⟩
    rw [retained,card_sdiff_of_subset sub,Nat.card_Icc]
    simp [show x≠y by omega,show x≠z by omega,show y≠z by omega]⟩

private lemma forget_bijective (k N : ℕ) (hN : 3≤N) : Function.Bijective (forgetOrder k N) := by
  constructor
  · rintro ⟨⟨x,y,z⟩,a,b,c,d,f⟩ ⟨⟨x',y',z'⟩,a',b',c',d',f'⟩ eqn
    change 0<x at a; change x<y at b; change y<z at c; change z≤N at d
    change 0<x' at a'; change x'<y' at b'; change y'<z' at c'; change z'≤N at d'
    have eq : retained N x y z = retained N x' y' z' := congrArg Subtype.val eqn
    have same (i : ℕ) (hi : 0 < i ∧ i ≤ N) : (i=x ∨ i=y ∨ i=z) ↔ (i=x' ∨ i=y' ∨ i=z') := by
      have h := Finset.ext_iff.mp eq i
      simp only [retained,mem_sdiff,mem_Icc,mem_insert,mem_singleton] at h
      tauto
    have lx := (same x (by omega)).mp (Or.inl rfl)
    have rx := (same x' (by omega)).mpr (Or.inl rfl)
    have ex : x=x' := by omega
    have lz := (same z (by omega)).mp (Or.inr (Or.inr rfl))
    have rz := (same z' (by omega)).mpr (Or.inr (Or.inr rfl))
    have ez : z=z' := by omega
    have ly := (same y (by omega)).mp (Or.inr (Or.inl rfl))
    have ey : y=y' := by omega
    exact Subtype.ext (by simp [ex,ey,ez])
  · rintro ⟨S,hsub,hcard,hfree⟩
    let H := Icc 1 N \ S
    have hH : H.card=3 := by
      change S.card=N-3 at hcard
      rw [show H=(Icc 1 N \ S) from rfl,card_sdiff_of_subset hsub,Nat.card_Icc,hcard]; omega
    obtain ⟨x,y,z,hxy,hyz,hh⟩ := sorted_holes hH
    have inc : ({x,y,z}:Finset ℕ) ⊆ Icc 1 N := hh ▸ (sdiff_subset : H ⊆ Icc 1 N)
    have hx := (mem_Icc.mp (inc (show x∈({x,y,z}:Finset ℕ) by simp))).1
    have hz := (mem_Icc.mp (inc (show z∈({x,y,z}:Finset ℕ) by simp))).2
    have out : retained N x y z=S := by
      unfold retained; rw [←hh]; ext i; simp only [H,mem_sdiff]; have hi : i∈S → i∈Icc 1 N := fun h => hsub h; tauto
    refine ⟨⟨(x,y,z),hx,hxy,hyz,hz,?f⟩,Subtype.ext out⟩
    exact out.symm ▸ hfree

/-- The number of size `N-3` sets avoiding a `k`-term progression. -/
theorem count_subsets {k N s : ℕ} (hs : N+s=4*k) (hN : 3*k≤N) (h4 : 4≤s) :
    Nat.card (Subsets k N) = layouts (s-2*((k+5)%6)) + layouts (s-2*((k+1)%6)) := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (forget_bijective k N (by omega)))]
  exact count_actual hs hN h4

end Erdos142ThreeHoles
