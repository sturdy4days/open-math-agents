import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Sharp diameter of direct interval embeddings that preserve progression-freeness

See `CyclicDiameter.md` for the prime classification, the odd-composite sparse case,
and the explicit sharp examples. The two prime endpoint cases were written in parallel
by another Codex worker on the same event team.
-/

namespace CyclicDiameter

/-- Integer representatives of a modular row, with a fixed positive residue step. -/
def Row (p D : ℤ) (k : ℕ) (u : ℕ→ℤ) (d : ℤ) : Prop :=
  0<d ∧ d<p ∧ (∀ i<k, 0≤u i ∧ u i≤D) ∧ ∀ i, i+1<k → u (i+1)-u i ≡ d [ZMOD p]

/-- The integer representatives alternate between forward and backward steps somewhere. -/
def Wraps (k : ℕ) (u : ℕ→ℤ) : Prop :=
  (∃ i, i+1<k ∧ u i<u (i+1)) ∧ ∃ i, i+1<k ∧ u (i+1)<u i

theorem two_steps {p D d : ℤ} {k : ℕ} {u : ℕ→ℤ} (row : Row p D k u d) (small : D<p)
    {i : ℕ} (hi : i+1<k) : u (i+1)-u i=d ∨ u (i+1)-u i=d-p := by
  obtain ⟨dpos,dlt,inside,steps⟩ := row
  have a := inside i (by omega)
  have b := inside (i+1) hi
  obtain ⟨t,eq⟩ := (Int.modEq_iff_dvd.mp (steps i hi))
  have ppos : 0<p := by omega
  by_cases ht : t≤ -1
  · have mul := mul_le_mul_of_nonneg_left ht ppos.le
    omega
  · by_cases h : 2≤t
    · have mul := mul_le_mul_of_nonneg_left h ppos.le
      omega
    · have : t=0 ∨ t=1 := by omega
      rcases this with rfl|rfl <;> simp at eq <;> omega

private theorem alternates {p D d : ℤ} {k : ℕ} {u : ℕ→ℤ}
    (row : Row p D k u d) (wrap : Wraps k u) (short : 3*D<2*p) :
    ∀ i, i+2<k → u (i+2)=u i+(2*d-p) := by
  obtain ⟨⟨a,ha,up⟩,⟨b,hb,down⟩⟩ := wrap
  have atI := row.2.2.1
  have small : D<p := by have := row.1; have := row.2.1; omega
  have a0 := atI a (by omega); have a1 := atI (a+1) ha
  have b0 := atI b (by omega); have b1 := atI (b+1) hb
  have := two_steps row small ha; have := two_steps row small hb
  have dpos := row.1; have dlt := row.2.1
  have cap1 : d≤D := by omega
  have cap2 : p-d≤D := by omega
  intro i hi
  have x0 := atI i (by omega); have x2 := atI (i+2) hi
  have h1 := two_steps row small (i:=i) (by omega)
  have h2 := two_steps row small (i:=i+1) (by omega)
  change u (i+2)-u (i+1)=d ∨ u (i+2)-u (i+1)=d-p at h2
  omega

private theorem even_walk {u : ℕ→ℤ} {s : ℤ} {k : ℕ}
    (next : ∀ i, i+2<k → u (i+2)=u i+s) (a n : ℕ) (last : a+2*n<k) :
    u (a+2*n)=u a+(n:ℤ)*s := by
  induction n with
  | zero => simp
  | succ n ih =>
    have last' : a+2*n+2<k := by omega
    rw [show a+2*(n+1)=a+2*n+2 by omega,next _ last',ih (by omega)]
    push_cast; ring

private theorem gap_span {u : ℕ→ℤ} {s D : ℤ} {k a m : ℕ} (hm : 2≤m)
    (sne : s≠0) (inside : ∀ i<k, 0≤u i ∧ u i≤D)
    (next : ∀ i, i+2<k → u (i+2)=u i+s) (length : a+2*m≤k) :
    |u (a+1)-u a| + |s| + (m:ℤ)-2 ≤ D := by
  have walk0 := even_walk next a (m-1) (by omega)
  have walk1 := even_walk next (a+1) (m-1) (by omega)
  rw [Nat.cast_sub (show 1≤m by omega),Nat.cast_one] at walk0 walk1
  have A := inside a (by omega); have B := inside (a+1) (by omega)
  have C := inside (a+2*(m-1)) (by omega); have E := inside (a+1+2*(m-1)) (by omega)
  rw [walk0] at C; rw [walk1] at E
  have mpos : 0≤(m:ℤ)-2 := by omega
  by_cases sp : 0≤s
  · rw [abs_of_nonneg sp]
    have mul := mul_nonneg mpos (show 0≤s-1 by omega)
    rcases abs_cases (u (a+1)-u a) with ⟨eq,_⟩|⟨eq,_⟩ <;> rw [eq] <;> nlinarith
  · rw [abs_of_neg (by omega : s<0)]
    have mul := mul_nonneg mpos (show 0≤ -s-1 by omega)
    rcases abs_cases (u (a+1)-u a) with ⟨eq,_⟩|⟨eq,_⟩ <;> rw [eq] <;> nlinarith

/-- Below the threshold every modular progression lifts to one monotone integer row. -/
theorem sharp_lower {b D d : ℤ} {k : ℕ} {u : ℕ→ℤ} (hk : 4≤k) (large : 3*(k:ℤ)≤2*b+1)
    (row : Row (2*b+1) D k u d) (wrap : Wraps k u) : b + ((k-1)/2:ℕ) ≤ D := by
  by_contra! bad
  have short : 3*D<2*(2*b+1) := by omega
  have next := alternates row wrap short
  have step0 := two_steps row (show D<2*b+1 by omega) (i:=0) (by omega)
  have step1 := two_steps row (show D<2*b+1 by omega) (i:=1) (by omega)
  have h0 := next 0 (by omega)
  simp only [Nat.zero_add] at step0 step1 h0
  have sne : 2*d-(2*b+1) ≠ 0 := by omega
  let m := k/2
  have hm : 2≤m := by dsimp [m]; omega
  have sp0 := gap_span (a:=0) hm sne row.2.2.1 next (by dsimp [m]; omega)
  simp only [Nat.zero_add] at sp0
  have dpos := row.1; have dlt := row.2.1
  have eo : k=2*m ∨ k=2*m+1 := by dsimp [m]; omega
  rcases eo with even|odd
  · rw [even] at bad
    rcases step0 with up|down <;> first | rw [up] at sp0 | rw [down] at sp0
    all_goals
      rcases abs_cases (2*d-(2*b+1)) with ⟨eq,_⟩|⟨eq,_⟩ <;> rw [eq] at sp0 <;>
      first | rw [abs_of_pos dpos] at sp0; omega | rw [abs_of_neg (by omega : d-(2*b+1)<0)] at sp0; omega
  · have sp1 := gap_span (a:=1) hm sne row.2.2.1 next (by omega)
    rw [odd] at bad
    rcases step0 with up|down <;> rcases step1 with up'|down' <;>
      rcases abs_cases (2*d-(2*b+1)) with ⟨eq,_⟩|⟨eq,_⟩ <;>
      simp_all only [abs_of_pos dpos,abs_of_neg (by omega : d-(2*b+1)<0)] <;> omega
end CyclicDiameter

namespace CyclicDiameter
open Finset

def point (b i : ℕ) := i/2 + if i%2=0 then b else 0

def witness (b k : ℕ) := (range k).image (point b)

def Free (k : ℕ) (A : Finset ℕ) : Prop := ∀ a d : ℕ, (∀ i<k, a+i*d ∈ A) → d=0

theorem witness_inside (b k : ℕ) : ∀ x ∈ witness b k, x ≤ b+(k-1)/2 := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.1 hx
  have := mem_range.1 hi
  unfold point; split <;> omega

theorem witness_free_span {b k : ℕ} (hk : 4≤k) (hl : k≤b+(k-1)/2) : Free k (witness b k) := by
  intro a d full
  by_contra d0
  let T := (range k).image (fun i => a+i*d)
  have inj : Function.Injective (fun i : ℕ => a+i*d) := fun i j h =>
    Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero d0) (Nat.add_left_cancel h)
  have tc : T.card=k := by simp [T,card_image_of_injective _ inj]
  have sub : T ⊆ witness b k := by
    intro x hx; obtain ⟨i,hi,rfl⟩ := mem_image.1 hx; exact full i (mem_range.1 hi)
  have sc : (witness b k).card ≤ k := card_image_le.trans_eq (card_range k)
  have eq := eq_of_subset_of_card_le sub (sc.trans_eq tc.symm)
  have inside (i : ℕ) (hi : i<k) : point b i ∈ T := by
    rw [eq]; exact mem_image.2 ⟨i,mem_range.2 hi,rfl⟩
  have zero : 0∈T := by simpa [point] using inside 1 (by omega)
  have one : 1∈T := by simpa [point] using inside 3 (by omega)
  have top : b+(k-1)/2∈T := by
    have h := inside (2*((k-1)/2)) (by omega)
    simpa [point,add_comm] using h
  obtain ⟨i,_,h0⟩ := mem_image.1 zero
  have az : a=0 := by omega
  subst a
  obtain ⟨j,_,h1⟩ := mem_image.1 one
  have dvd : d∣1 := ⟨j,by simpa [mul_comm] using h1.symm⟩
  have done := Nat.dvd_one.mp dvd
  obtain ⟨t,ht,htb⟩ := mem_image.1 top
  have := mem_range.1 ht; rw [done,mul_one,zero_add] at htb; omega

theorem witness_free {b k : ℕ} (hk : 4≤k) (hl : 3*k≤2*b+1) : Free k (witness b k) :=
  witness_free_span hk (by omega)

private theorem point_identity (b i : ℕ) : b+i*(b+1) = point b i + ((i+1)/2)*(2*b+1) := by
  obtain even|odd : i=2*(i/2) ∨ i=2*(i/2)+1 := by omega
  · have rem : i%2=0 := by omega
    have up : (i+1)/2=i/2 := by omega
    simp only [point,if_pos rem,up]
    nlinarith [congrArg (· * (b+1)) even]
  · have rem : ¬i%2=0 := by omega
    have up : (i+1)/2=i/2+1 := by omega
    simp only [point,if_neg rem,add_zero,up]
    nlinarith [congrArg (· * (b+1)) odd]

/-- The explicit cyclic progression contained in the embedded witness. -/
theorem witness_cyclic (b k : ℕ) : ∀ i<k,
    (b : ZMod (2*b+1)) + (i:ZMod (2*b+1))*(b+1) ∈ (witness b k).image (fun n : ℕ => (n : ZMod (2*b+1))) := by
  intro i hi
  refine mem_image.2 ⟨point b i,mem_image.2 ⟨i,mem_range.2 hi,rfl⟩,?_⟩
  have eq := congrArg (fun n : ℕ => (n : ZMod (2*b+1))) (point_identity b i)
  have modzero : ((2*b+1:ℕ):ZMod (2*b+1))=0 := ZMod.natCast_self ..
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] at eq modzero
  rw [modzero,mul_zero,add_zero] at eq
  exact eq.symm

theorem witness_step_nonzero {b : ℕ} (h : 0<b) : (b+1:ZMod (2*b+1)) ≠ 0 := by
  have d : ¬(2*b+1)∣(b+1) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  simpa only [Nat.cast_add,Nat.cast_one] using ((ZMod.natCast_eq_zero_iff (b+1) (2*b+1)).not.mpr d)

end CyclicDiameter

namespace CyclicDiameter
open Finset

private theorem affine_of_const {u : ℕ→ℤ} {k : ℕ} {s : ℤ}
    (step : ∀ i, i+1<k → u (i+1)-u i=s) : ∀ i<k, u i=u 0+(i:ℤ)*s := by
  intro i; induction i with
  | zero => simp
  | succ i ih => intro hi; have old := ih (by omega); have ne := step i hi; push_cast; linarith

private theorem affine_rows {p D d : ℤ} {k : ℕ} {u : ℕ→ℤ} (row : Row p D k u d) (small : D<p)
    (no : ¬Wraps k u) :
    (∀ i<k, u i=u 0+(i:ℤ)*d) ∨ (∀ i<k, u i=u 0+(i:ℤ)*(d-p)) := by
  have dpos := row.1; have dlt := row.2.1
  by_cases up : ∃ i, i+1<k ∧ u i < u (i+1)
  · left; apply affine_of_const; intro i hi
    rcases two_steps row small hi with h|h; exact h
    exact (no ⟨up,i,hi,by omega⟩).elim
  · right; apply affine_of_const; intro i hi
    rcases two_steps row small hi with h|h; exact (up ⟨i,hi,by omega⟩).elim; exact h

def CyclicFree (k p : ℕ) (A : Finset ℕ) : Prop := ∀ a d : ZMod p,
  (∀ i<k, a+(i:ZMod p)*d ∈ A.image (fun n : ℕ => (n:ZMod p))) → d=0

/-- Transfer an integer no-wrap criterion to the cyclic-group formulation. -/
theorem safe_from_rigidity {b k D : ℕ} (hk : 4≤k) (smallN : D<2*b+1)
    (rigid : ∀ (a d : ZMod (2*b+1)) (v : ℕ→ℕ), d≠0 →
      (∀ i<k, (v i : ZMod (2*b+1))=a+(i:ZMod (2*b+1))*d) →
      Row (2*(b:ℤ)+1) D k (fun i => (v i:ℤ)) d.val → ¬Wraps k (fun i => (v i:ℤ)))
    {A : Finset ℕ} (inside : ∀ n∈A, n≤D) (free : Free k A) : CyclicFree k (2*b+1) A := by
  intro a d full
  by_contra nz
  let p := 2*b+1
  have : NeZero p := ⟨by dsimp [p]; omega⟩
  have : NeZero (2*b+1) := ‹NeZero p›
  have pos : 0<d.val := by
    apply Nat.pos_of_ne_zero
    intro h; apply nz
    rw [←ZMod.natCast_zmod_val d,h,Nat.cast_zero]
  have lt : d.val<p := ZMod.val_lt d
  have chooseV (i : ℕ) : ∃ x : ℕ, i<k → x∈A ∧ (x : ZMod p)=a+(i:ZMod p)*d := by
    by_cases hi : i<k
    · obtain ⟨x,hx,cast⟩ := mem_image.1 (full i hi); exact ⟨x, fun _ => ⟨hx,cast⟩⟩
    · exact ⟨0,fun f => (hi f).elim⟩
  choose v hv using chooseV
  let u (i : ℕ) : ℤ := v i
  have row : Row (2*(b:ℤ)+1) D k u d.val := by
    refine ⟨by exact_mod_cast pos,by exact_mod_cast lt,?_,?_⟩
    · intro i hi; exact ⟨by dsimp [u]; positivity,by dsimp [u]; exact_mod_cast inside _ (hv i hi).1⟩
    · intro i hi
      change (v (i+1):ℤ)-v i ≡ (d.val:ℤ) [ZMOD 2*(b:ℤ)+1]
      rw [show 2*(b:ℤ)+1=(p:ℤ) by dsimp [p]]
      apply (ZMod.intCast_eq_intCast_iff _ _ p).1
      push_cast
      rw [(hv (i+1) hi).2,(hv i (by omega)).2,ZMod.natCast_zmod_val]
      push_cast; ring
  have nowrap : ¬Wraps k u := rigid a d v nz (fun i hi => (hv i hi).2) row
  have small : (D:ℤ)<2*(b:ℤ)+1 := by exact_mod_cast smallN
  rcases affine_rows row small nowrap with plus|minus
  · have bad := free (v 0) d.val (by
      intro i hi
      have e := plus i hi
      dsimp [u] at e
      have eq : v i=v 0+i*d.val := by exact_mod_cast e
      rw [←eq]; exact (hv i hi).1)
    omega
  · have bad := free (v (k-1)) (p-d.val) (by
      intro i hi
      have f := minus (k-1-i) (by omega)
      have g := minus (k-1) (by omega)
      have ic : i≤k-1 := by omega
      have one : 1≤k := by omega
      have eq : v (k-1-i) = v (k-1)+i*(p-d.val) := by
        apply Int.ofNat_inj.mp
        push_cast [Nat.cast_sub lt.le,Nat.cast_sub ic,Nat.cast_sub one]
        dsimp [u] at f g
        push_cast [Nat.cast_sub ic,Nat.cast_sub one] at f g
        dsimp [p]; nlinarith
      rw [←eq]; exact (hv _ (by omega)).1)
    omega

/-- The direct embedding into an odd cyclic group preserves every progression-free subset
of [0,D] below the stated sharp diameter when the modulus is at least 3k. -/
theorem safe_lift {b k D : ℕ} (hk : 4≤k) (large : 3*k≤2*b+1) (narrow : D<b+(k-1)/2)
    {A : Finset ℕ} (inside : ∀ n∈A, n≤D) (free : Free k A) : CyclicFree k (2*b+1) A := by
  apply safe_from_rigidity hk (by omega) _ inside free
  intro a d v _ _ row wrap
  have lo := sharp_lower hk (by exact_mod_cast large) row wrap
  exact (show ¬ ((b:ℤ)+((k-1)/2:ℕ) ≤ (D:ℤ)) by exact_mod_cast narrow.not_ge) lo

/-- Exact diameter criterion for the universal preservation of k-AP-freeness. -/
theorem threshold_iff {b k D : ℕ} (hk : 4≤k) (large : 3*k≤2*b+1) :
    (∀ A : Finset ℕ, (∀ x∈A, x≤D) → Free k A → CyclicFree k (2*b+1) A) ↔ D<b+(k-1)/2 := by
  constructor
  · intro all
    by_contra! far
    have safe := all (witness b k) (fun x hx => (witness_inside b k x hx).trans far) (witness_free hk large)
    exact witness_step_nonzero (b:=b) (by omega) (safe b (b+1) (witness_cyclic b k))
  · intro cut A; exact safe_lift hk large cut
end CyclicDiameter

namespace CyclicDiameter
open Finset

theorem prime_row_injective {p k : ℕ} (hp : p.Prime) (hk : k≤p) (a d : ZMod p) (dn : d≠0) :
    Set.InjOn (fun i : ℕ => a+(i:ZMod p)*d) (↑(range k) : Set ℕ) := by
  have : Fact p.Prime := ⟨hp⟩
  intro i hi j hj eq
  have mid : (i:ZMod p)=(j:ZMod p) := mul_right_cancel₀ dn (add_left_cancel eq)
  have val := congrArg ZMod.val mid
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt ((mem_range.1 hi).trans_le hk),
    Nat.mod_eq_of_lt ((mem_range.1 hj).trans_le hk)] using val

theorem prime_row_full {p : ℕ} (hp : p.Prime) (a d r : ZMod p) (dn : d≠0) :
    ∃ i < p, a+(i:ZMod p)*d=r := by
  have : Fact p.Prime := ⟨hp⟩
  let t := (r-a)/d
  exact ⟨t.val,ZMod.val_lt _,by rw [ZMod.natCast_zmod_val]; dsimp [t]; field_simp; ring⟩
end CyclicDiameter

namespace CyclicDiameter
open Finset

/-- All but the first site of a wrapped injective row avoid the translate of the unused
terminal interval. This gives the diameter bound without a sparseness assumption. -/
theorem translated_gap {p D d : ℤ} {k : ℕ} {u : ℕ → ℤ} (hk : 2≤k)
    (small : D<p) (row : Row p D k u d) (wrap : Wraps k u)
    (inj : Set.InjOn u (↑(range k) : Set ℕ)) : (k:ℤ) ≤ 2*D+3-p := by
  obtain ⟨⟨a,ha,up⟩,⟨b,hb,down⟩⟩ := wrap
  have inside := row.2.2.1
  have aq := inside a (by omega); have aq1 := inside (a+1) ha
  have bq := inside b (by omega); have bq1 := inside (b+1) hb
  have dpos := row.1; have dlt := row.2.1
  have sa := two_steps row small ha; have sb := two_steps row small hb
  have dcap : d≤D := by omega
  have ecap : p-d≤D := by omega
  let I : Finset ℤ := Icc 0 D
  let J : Finset ℤ := Ico (D+1+d-p) d
  have jsub : J⊆I := by
    intro z hz; obtain ⟨hl,hu⟩ := mem_Ico.1 hz; exact mem_Icc.2 ⟨by omega,by omega⟩
  have cnt : (range (k-1)).card ≤ (I \ J).card := by
    apply card_le_card_of_injOn (fun i => u (i+1))
    · intro i hi
      have il : i<k-1 := mem_range.1 hi
      have h := inside (i+1) (by omega)
      refine mem_sdiff.2 ⟨mem_Icc.2 h,?_⟩
      intro hz
      change u (i+1) ∈ Ico (D+1+d-p) d at hz
      obtain ⟨lo,top⟩ := mem_Ico.1 hz
      have vi := inside i (by omega)
      have s := two_steps row small (i:=i) (by omega)
      omega
    · intro i hi j hj eq
      have a := mem_range.1 hi; have b := mem_range.1 hj
      have out := inj (x₁:=i+1) (x₂:=j+1) (mem_range.2 (by omega)) (mem_range.2 (by omega)) eq
      omega
  rw [card_range,card_sdiff_of_subset jsub] at cnt
  have lenI : (I.card:ℤ)=D+1 := by dsimp [I]; rw [Int.card_Icc]; omega
  have lenJ : (J.card:ℤ)=p-D-1 := by dsimp [J]; rw [Int.card_Ico]; omega
  omega

/-- At every prime, the sharp interval-size criterion up to k=p-2. -/
theorem prime_threshold_iff {b k D : ℕ} (hp : (2*b+1).Prime) (hk : 4≤k) (room : k+2≤2*b+1) :
    (∀ A : Finset ℕ, (∀ x∈A, x≤D) → Free k A → CyclicFree k (2*b+1) A) ↔ D<b+(k-1)/2 := by
  constructor
  · intro all
    by_contra! far
    have safe := all (witness b k) (fun x hx => (witness_inside b k x hx).trans far) (witness_free_span hk (by omega))
    exact witness_step_nonzero (b:=b) (by omega) (safe b (b+1) (witness_cyclic b k))
  · intro small A ain free
    apply safe_from_rigidity hk (by omega) _ ain free
    intro a d v dn cast row wrap
    have ci := prime_row_injective hp (show k≤2*b+1 by omega) a d dn
    have inj : Set.InjOn (fun i => (v i:ℤ)) (↑(range k) : Set ℕ) := by
      intro i hi j hj eq
      apply ci hi hj
      change a+(i:ZMod (2*b+1))*d=a+(j:ZMod (2*b+1))*d
      change (v i:ℤ)=(v j:ℤ) at eq
      rw [←cast i (mem_range.1 hi),←cast j (mem_range.1 hj)]
      exact congrArg (fun n : ℕ => (n:ZMod (2*b+1))) (by exact_mod_cast eq : v i=v j)
    have gap := translated_gap (show 2≤k by omega) (show (D:ℤ)<2*(b:ℤ)+1 by omega) row wrap inj
    omega

/-- When the requested row exceeds the prime modulus it visits every residue. -/
theorem threshold_beyond_prime {p k D : ℕ} (prime : p.Prime) (pk : p<k) :
    (∀ A : Finset ℕ, (∀ x∈A, x≤D) → Free k A → CyclicFree k p A) ↔ D<p-1 := by
  have : NeZero p := ⟨prime.ne_zero⟩
  constructor
  · intro all
    by_contra! far
    have free : Free k (range p) := by
      intro a d row
      have last := mem_range.1 (row (k-1) (by have := prime.pos; omega))
      by_contra nz
      have mul := Nat.mul_le_mul_left (k-1) (show 1≤d by omega)
      omega
    have safe := all (range p) (fun x hx => by have := mem_range.1 hx; omega) free
    have falsezero := safe 0 1 (by
      intro i hi; rw [zero_add,mul_one]
      exact mem_image.2 ⟨(i:ZMod p).val,mem_range.2 (ZMod.val_lt _),ZMod.natCast_zmod_val _⟩)
    have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by have := prime.two_le; omega)
    exact one_ne_zero falsezero
  · intro small A ain free a d all
    by_contra dn
    obtain ⟨i,ip,eq⟩ := prime_row_full prime a d ((p-1:ℕ):ZMod p) dn
    obtain ⟨x,xA,cast⟩ := mem_image.1 (all i (ip.trans pk))
    rw [eq] at cast
    have hval := congrArg ZMod.val cast
    have xp := ain x xA
    have pos := prime.pos
    simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (show x<p by omega),Nat.mod_eq_of_lt (show p-1<p by omega)] at hval
    omega
end CyclicDiameter

namespace CyclicDiameter
open Finset

/-- At diameter at most p, only residue zero can have two representatives. -/
private theorem repr_le_prime {p n : ℕ} [NeZero p] {A : Finset ℕ}
    (inside : ∀ y ∈ A, y ≤ p) (hn : n < p)
    (mem : (n : ZMod p) ∈ A.image fun x : ℕ => (x : ZMod p)) :
    n ∈ A ∨ (n=0 ∧ p ∈ A) := by
  obtain ⟨x,hx,eq⟩ := mem_image.mp mem
  have val := congrArg ZMod.val eq
  simp only [ZMod.val_natCast,Nat.mod_eq_of_lt hn] at val
  rcases lt_or_eq_of_le (inside x hx) with lt|rfl
  · rw [Nat.mod_eq_of_lt lt] at val
    exact Or.inl (val ▸ hx)
  · rw [Nat.mod_self] at val
    exact Or.inr ⟨val.symm,hx⟩

private def predSet (p : ℕ) := (range p).erase 1
private def atSet (p : ℕ) := insert (p+1) (predSet p)

private theorem predSet_free {p : ℕ} (hp : 5 ≤ p) : Free (p-1) (predSet p) := by
  intro a d terms
  by_contra nonzero
  have last := mem_erase.mp (terms (p-2) (by omega))
  have bound := mem_range.mp last.2
  have step : d=1 := by
    by_contra ne
    have := Nat.mul_le_mul_left (p-2) (show 2 ≤ d by omega)
    omega
  subst d
  simp only [Nat.mul_one] at bound
  have one := (mem_erase.mp (terms (1-a) (by omega))).1
  simp only [Nat.mul_one] at one
  omega

private theorem atSet_free {p : ℕ} (hp : 5 ≤ p) : Free p (atSet p) := by
  have inside {x : ℕ} (hx : x ∈ atSet p) : x ≤ p+1 := by
    rcases mem_insert.mp hx with rfl|h
    · exact le_rfl
    · have := mem_range.mp (mem_erase.mp h).2
      omega
  have excluding {x : ℕ} (hx : x ∈ atSet p) : x≠1 ∧ x≠p := by
    rcases mem_insert.mp hx with rfl|h
    · omega
    · obtain ⟨ne,hx⟩ := mem_erase.mp h
      have := mem_range.mp hx
      omega
  intro a d terms
  by_contra nonzero
  have bound := inside (terms (p-1) (by omega))
  have step : d=1 := by
    by_contra ne
    have := Nat.mul_le_mul_left (p-1) (show 2 ≤ d by omega)
    omega
  subst d
  simp only [Nat.mul_one] at bound
  by_cases small : a ≤ 1
  · have one := (excluding (terms (1-a) (by omega))).1
    simp only [Nat.mul_one] at one
    omega
  · have missing := (excluding (terms (p-a) (by omega))).2
    simp only [Nat.mul_one] at missing
    omega

/-- For k=p−1, the first unsafe interval has diameter p−1. -/
theorem threshold_pred_prime {p D : ℕ} (prime : p.Prime) (hp : 5 ≤ p) :
    (∀ A : Finset ℕ, (∀ x ∈ A, x ≤ D) → Free (p-1) A → CyclicFree (p-1) p A) ↔ D < p-1 := by
  let _ : Fact p.Prime := ⟨prime⟩
  constructor
  · intro safe
    by_contra! wide
    have ok := safe (predSet p) (fun x hx => by have := mem_range.mp (mem_erase.mp hx).2; omega)
      (predSet_free hp)
    apply one_ne_zero (α:=ZMod p)
    apply ok 2 1
    intro i hi
    by_cases h : 2+i < p
    · exact mem_image.mpr ⟨2+i, mem_erase.mpr ⟨by omega,mem_range.mpr h⟩,by push_cast; ring⟩
    · have wrap : 2+i=p := by omega
      have cast := congrArg (fun n : ℕ => (n : ZMod p)) wrap
      push_cast at cast
      exact mem_image.mpr ⟨0,mem_erase.mpr ⟨by decide,mem_range.mpr (by omega)⟩,by simpa using cast.symm⟩
  · intro small A inc free a d row
    by_contra nz
    have narrow : ∀ x ∈ A, x ≤ p := fun x hx => by have := inc x hx; omega
    have noP : p ∉ A := fun h => by have := inc p h; omega
    have missing : ((p-1 : ℕ) : ZMod p) ∉ A.image (fun x : ℕ => (x : ZMod p)) := by
      intro mem
      rcases repr_le_prime narrow (by omega : p-1 < p) mem with h|⟨_,h⟩
      · have := inc _ h; omega
      · exact noP h
    obtain ⟨j,lt,ej⟩ := prime_row_full prime a d ((p-1 : ℕ) : ZMod p) nz
    have jj : j=p-1 := by
      by_contra ne
      exact missing (ej ▸ row j (by omega))
    have fill (i : ℕ) (hi : i < p-1) : i ∈ A := by
      obtain ⟨l,hl,el⟩ := prime_row_full prime a d (i : ZMod p) nz
      have elow : l < p-1 := by
        by_contra notlt
        have eq : l=j := by omega
        rw [eq,ej] at el
        have val := congrArg ZMod.val el
        simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (show p-1 < p by omega),
          Nat.mod_eq_of_lt (show i < p by omega)] at val
        omega
      have mem := el ▸ row l elow
      exact (repr_le_prime narrow (by omega : i < p) mem).resolve_right (fun h => noP h.2)
    exact Nat.one_ne_zero (free 0 1 (by simpa using fill))

/-- For k=p, lifting stays safe through diameter p. The first unsafe
diameter is p+1. -/
theorem threshold_at_prime {p D : ℕ} (prime : p.Prime) (hp : 5 ≤ p) :
    (∀ A : Finset ℕ, (∀ x ∈ A, x ≤ D) → Free p A → CyclicFree p p A) ↔ D < p+1 := by
  let _ : Fact p.Prime := ⟨prime⟩
  constructor
  · intro safe
    by_contra! wide
    have ok := safe (atSet p) (fun x hx => by
      rcases mem_insert.mp hx with rfl|h
      · omega
      · have := mem_range.mp (mem_erase.mp h).2; omega) (atSet_free hp)
    apply one_ne_zero (α:=ZMod p)
    apply ok 0 1
    intro i hi
    by_cases h : i=1
    · subst i
      exact mem_image.mpr ⟨p+1,mem_insert_self _ _,by push_cast; simp⟩
    · exact mem_image.mpr ⟨i,mem_insert_of_mem (mem_erase.mpr ⟨h,mem_range.mpr hi⟩),by simp⟩
  · intro small A inc free a d row
    by_contra nz
    have narrow : ∀ x ∈ A, x ≤ p := fun x hx => by have := inc x hx; omega
    have fill (i : ℕ) (hi : i < p) : i ∈ A ∨ (i=0 ∧ p ∈ A) := by
      obtain ⟨j,hj,ej⟩ := prime_row_full prime a d (i : ZMod p) nz
      exact repr_le_prime narrow hi (ej ▸ row j hj)
    rcases fill 0 (by omega) with atzero|⟨_,atlast⟩
    · apply Nat.one_ne_zero (free 0 1 ?_)
      intro i hi
      rcases fill i hi with h|⟨rfl,_⟩ <;> simp_all
    · apply Nat.one_ne_zero (free 1 1 ?_)
      intro i hi
      simp only [Nat.mul_one]
      by_cases last : 1+i=p
      · simpa [last] using atlast
      · exact (fill (1+i) (by omega)).resolve_right (fun h => by omega)

end CyclicDiameter

namespace CyclicDiameter
open Finset

/-- Least diameter of an interval admitting an integer k-AP-free set whose direct
reduction contains a nonconstant modular k-AP, for a prime modulus and k≥4. -/
def criticalDiameter (p k : ℕ) : ℕ :=
  if k+2≤p then p/2+(k-1)/2 else if k=p then p+1 else p-1

/-- Exact no-wrap criterion for the direct embedding at every prime and every k≥4. -/
theorem prime_classification {p k D : ℕ} (prime : p.Prime) (hk : 4≤k) :
    (∀ A : Finset ℕ, (∀ x∈A, x≤D) → Free k A → CyclicFree k p A) ↔ D<criticalDiameter p k := by
  by_cases room : k+2≤p
  · obtain ⟨b,hb⟩ := prime.odd_of_ne_two (by omega)
    have bp : p=2*b+1 := by omega
    subst p
    have floor : (2*b+1)/2=b := by omega
    simpa [criticalDiameter,room,floor] using (prime_threshold_iff (D:=D) prime hk room)
  · by_cases same : k=p
    · subst k
      have hp : 5≤p := by
        by_contra! small
        have eq : p=4 := by omega
        subst p; exact (by decide : ¬Nat.Prime 4) prime
      simpa [criticalDiameter,room] using threshold_at_prime (D:=D) prime hp
    · by_cases pred : k+1=p
      · have hp : 5≤p := by omega
        have ke : k=p-1 := by omega
        simpa only [criticalDiameter,if_neg room,if_neg same,← ke] using threshold_pred_prime (D:=D) prime hp
      · have pk : p<k := by omega
        simpa [criticalDiameter,room,same] using threshold_beyond_prime (D:=D) prime pk

/-- At the first unsafe diameter the failure has a concrete finite set as a witness. -/
theorem exact_first_counterexample {p k : ℕ} (prime : p.Prime) (hk : 4≤k) :
    ∃ A : Finset ℕ, (∀ x∈A, x≤criticalDiameter p k) ∧ Free k A ∧ ¬CyclicFree k p A := by
  classical
  have notAll := (prime_classification (D:=criticalDiameter p k) prime hk).not.mpr (lt_irrefl _)
  push Not at notAll
  exact notAll
end CyclicDiameter

#print axioms CyclicDiameter.sharp_lower
#print axioms CyclicDiameter.witness_inside
#print axioms CyclicDiameter.witness_free_span
#print axioms CyclicDiameter.witness_cyclic
#print axioms CyclicDiameter.witness_step_nonzero
#print axioms CyclicDiameter.threshold_iff
#print axioms CyclicDiameter.translated_gap
#print axioms CyclicDiameter.prime_threshold_iff
#print axioms CyclicDiameter.threshold_pred_prime
#print axioms CyclicDiameter.threshold_at_prime
#print axioms CyclicDiameter.threshold_beyond_prime
#print axioms CyclicDiameter.prime_classification
#print axioms CyclicDiameter.exact_first_counterexample
