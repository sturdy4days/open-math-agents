import CyclicDiameter

/-!
# Exact interval thresholds for lifting arithmetic progressions, all positive moduli

See `AllCyclicDiameters.md` for the formulas, witnesses and reproduction instructions.
-/

namespace CyclicDiameter
open Finset

private theorem proper_gcd_bound {p u : ℕ} (up : 0<u) (ul : u<p) :
    p.gcd u ≤ p/p.minFac := by
  let g := p.gcd u
  have gp : 0<g := Nat.gcd_pos_of_pos_right p up
  have gd : g∣p := Nat.gcd_dvd_left p u
  have gl : g<p := (Nat.le_of_dvd up (Nat.gcd_dvd_right p u)).trans_lt ul
  have eq : (p/g)*g=p := Nat.div_mul_cancel gd
  have two : 2≤p/g := by
    have posdiv : 1 ≤ p/g := Nat.div_pos gl.le gp
    have notone : 1 ≠ p/g := by intro z; rw [←z,one_mul] at eq; omega
    exact lt_of_le_of_ne posdiv notone
  have mf := Nat.minFac_le_of_dvd two (Nat.div_dvd_of_dvd gd)
  exact (Nat.le_div_iff_mul_le (Nat.minFac_pos _)).2
    (by simpa [mul_comm] using (Nat.mul_le_mul_right g mf).trans_eq eq)

/-- A repeated residue forces its full orbit into the interval. Its top representative
is at least p-gcd(d,p), hence at least p-p/minFac(p). -/
theorem repeating_orbit_span {p k D : ℕ} (hp : 1<p) (small : D<p) (a d : ZMod p) (dn : d≠0)
    (v : ℕ→ℕ) (inside : ∀ i<k, v i≤D) (row : ∀ i<k, (v i:ZMod p)=a+(i:ZMod p)*d)
    (rep : ¬ Set.InjOn (fun i => (v i:ℤ)) (↑(range k) : Set ℕ)) : p-p/p.minFac≤D := by
  classical
  have : NeZero p := ⟨by omega⟩
  have up : 0<d.val := by
    by_contra! h
    apply dn; rw [← ZMod.natCast_zmod_val d,show d.val=0 by omega,Nat.cast_zero]
  let g := p.gcd d.val
  have gp : 0<g := Nat.gcd_pos_of_pos_right p up
  have gd : g∣p := Nat.gcd_dvd_left ..
  have gle : g≤p := Nat.le_of_dvd (by omega) gd
  have eqp : (p/g)*g=p := Nat.div_mul_cancel gd
  have apos := ZMod.val_lt a
  have aquot : a.val/g < p/g := (Nat.div_lt_iff_lt_mul gp).2 (by simpa [eqp] using apos)
  let c := p/g-1-a.val/g
  let y := a.val%g + (p-g)
  have ylt : y<p := by have := Nat.mod_lt a.val gp; dsimp [y]; omega
  have height : a.val+c*g=y := by
    have coeff : a.val/g+c+1=p/g := by dsimp [c]; omega
    have mul := congrArg (· * g) coeff
    change (a.val/g+c+1)*g=(p/g)*g at mul
    rw [Nat.add_mul,Nat.add_mul,one_mul,eqp] at mul
    have div := Nat.mod_add_div a.val g
    rw [mul_comm g] at div
    dsimp [y]; omega
  have hit : a+((c:ZMod p)*d⁻¹)*d=(y:ZMod p) := by
    rw [mul_assoc,mul_comm d⁻¹ d,ZMod.mul_inv_eq_gcd,Nat.gcd_comm d.val p]
    have cast := congrArg (fun x : ℕ => (x:ZMod p)) height
    simpa only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val] using cast
  let t := ((c:ZMod p)*d⁻¹).val
  have tx : a+(t:ZMod p)*d=(y:ZMod p) := by simpa [t] using hit
  have collision : ∃ i<k, ∃ j<k, i<j ∧ v i=v j := by
    by_contra! no
    apply rep
    intro i hi j hj eq
    change (v i:ℤ)=(v j:ℤ) at eq
    have eq' : v i=v j := by exact_mod_cast eq
    have hi' := mem_range.1 hi; have hj' := mem_range.1 hj
    rcases lt_trichotomy i j with lt|e|gt
    · exact (no i hi' j hj' lt eq').elim
    · exact e
    · exact (no j hj' i hi' gt eq'.symm).elim
  obtain ⟨i,hi,j,hj,ij,eq⟩ := collision
  let L := j-i
  have lp : 0<L := by dsimp [L]; omega
  have period : (L:ZMod p)*d=0 := by
    have e : a+(i:ZMod p)*d = a+(j:ZMod p)*d := by rw [←row i hi,←row j hj,eq]
    dsimp [L]; rw [Nat.cast_sub ij.le,sub_mul,←add_left_cancel e,sub_self]
  have referred : ((t%L:ℕ):ZMod p)*d=(t:ZMod p)*d := by
    have decomp := congrArg (fun n : ℕ => (n:ZMod p)) (Nat.mod_add_div t L)
    push_cast at decomp
    rw [←decomp,add_mul,mul_right_comm (L:ZMod p) _ d,period,zero_mul,add_zero]
  have ti : t%L<k := (Nat.mod_lt t lp).trans_le (by dsimp [L]; omega)
  have eq := (row _ ti).trans ((congrArg (a+·) referred).trans tx)
  have cap := inside _ ti
  have val := congrArg ZMod.val eq
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (cap.trans_lt small),Nat.mod_eq_of_lt ylt] at val
  have bound := proper_gcd_bound up (ZMod.val_lt d)
  change g≤p/p.minFac at bound
  dsimp [y] at val
  omega
end CyclicDiameter

namespace CyclicDiameter
open Finset

private theorem small_card_free {A : Finset ℕ} {k : ℕ} (size : A.card<k) : Free k A := by
  intro a d row
  by_contra dn
  let T := (range k).image (fun i => a+i*d)
  have inj : Function.Injective (fun i : ℕ => a+i*d) := fun _ _ eq =>
    Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero dn) (Nat.add_left_cancel eq)
  have tc : T.card=k := by simp [T,card_image_of_injective _ inj]
  have sub : T⊆A := by intro x hx; obtain ⟨i,hi,rfl⟩ := mem_image.1 hx; exact row i (mem_range.1 hi)
  have := card_le_card sub; omega

/-- A proper subgroup of order s is a k-free counterexample as soon as k>s. -/
theorem subgroup_obstruction {p s g k : ℕ} (factor : s*g=p) (gp : 0<g) (gl : g<p) (sk : s<k) :
    ∃ A : Finset ℕ, (∀ x∈A, x≤p-g) ∧ Free k A ∧ ¬CyclicFree k p A := by
  let A := (range s).image (fun j => j*g)
  have spos : 0<s := by by_contra! z; have := Nat.eq_zero_of_le_zero z; rw [this,zero_mul] at factor; omega
  refine ⟨A,?_,small_card_free ((card_image_le.trans_eq (card_range s)).trans_lt sk),?_⟩
  · intro x hx; obtain ⟨j,hj,rfl⟩ := mem_image.1 hx
    have le := Nat.mul_le_mul_right g (show j+1≤s from mem_range.1 hj)
    rw [Nat.add_mul,one_mul,factor] at le; omega
  · intro free
    have zero := free 0 (g:ZMod p) (by
      intro i hi
      refine mem_image.2 ⟨(i%s)*g,mem_image.2 ⟨i%s,mem_range.2 (Nat.mod_lt i spos),rfl⟩,?_⟩
      have eq := congrArg (fun n : ℕ => (n:ZMod p)) (Nat.mod_add_div i s)
      have es : (s:ZMod p)*(g:ZMod p)=0 := by rw [←Nat.cast_mul,factor,ZMod.natCast_self]
      push_cast at eq ⊢
      rw [zero_add,←eq,add_mul,mul_right_comm (s:ZMod p) _ (g:ZMod p),es,zero_mul,add_zero])
    exact Nat.not_dvd_of_pos_of_lt gp gl ((ZMod.natCast_eq_zero_iff ..).1 zero)

/-- The first unsafe diameter for every odd composite modulus p>1 and every k≥4. -/
theorem odd_composite_threshold {b k D : ℕ} (hb : 0<b) (np : ¬(2*b+1).Prime) (hk : 4≤k) :
    (∀ A : Finset ℕ, (∀ x∈A, x≤D) → Free k A → CyclicFree k (2*b+1) A) ↔
      D<min (b+(k-1)/2) ((2*b+1)-(2*b+1)/(2*b+1).minFac) := by
  let p := 2*b+1
  let s := p.minFac
  let g := p/s
  have pp : 1<p := by dsimp [p]; omega
  have spr : s.Prime := Nat.minFac_prime (by omega)
  have sd : s∣p := Nat.minFac_dvd p
  have s3 : 3≤s := by
    have base := spr.two_le
    by_contra! small
    have eq : s=2 := by omega
    rw [eq] at sd
    obtain ⟨u,hu⟩ := sd
    dsimp [p] at hu; omega
  have slt : s<p := by
    have le := Nat.le_of_dvd (show 0<p by omega) sd
    have ne : s≠p := by intro eq; apply np; change p.Prime; rwa [←eq]
    omega
  have factor : s*g=p := Nat.mul_div_cancel' sd
  have gp : 0<g := Nat.div_pos slt.le (by omega)
  have gd : g∣p := Nat.div_dvd_of_dvd sd
  have g2 : 2≤g := by
    have ne : 1≠g := by intro eq; rw [←eq,mul_one] at factor; omega
    exact lt_of_le_of_ne gp ne
  have sg : s≤g := Nat.minFac_le_of_dvd g2 gd
  have glarge : 3*g≤p := (Nat.mul_le_mul_right g s3).trans_eq factor
  have glt : g<p := by omega
  have pdef : p=2*b+1 := rfl
  change _ ↔ D<min (b+(k-1)/2) (p-g)
  constructor
  · intro safe
    have half_guard (size : k+2≤p) : D<b+(k-1)/2 := by
      by_contra! far
      have bad := safe (witness b k) (fun x hx => (witness_inside b k x hx).trans far) (witness_free_span hk (by omega))
      exact witness_step_nonzero hb (bad b (b+1) (witness_cyclic b k))
    have orbit_guard (size : s<k) : D<p-g := by
      by_contra! far
      obtain ⟨A,ain,af,fail⟩ := subgroup_obstruction factor gp glt size
      exact fail (safe A (fun x hx => (ain x hx).trans far) af)
    by_cases sk : k≤s
    · have cut := half_guard (by omega)
      exact lt_min cut (by omega)
    · have cut := orbit_guard (by omega)
      by_cases room : k+2≤p
      · exact lt_min (half_guard room) cut
      · exact lt_min (by omega) cut
  · intro cut A ain af
    obtain ⟨half,proper⟩ := lt_min_iff.1 cut
    have small : D<p := by omega
    apply safe_from_rigidity hk small _ ain af
    intro a d v dn cast row wrap
    by_cases inj : Set.InjOn (fun i => (v i:ℤ)) (↑(range k) : Set ℕ)
    · have gap := translated_gap (show 2≤k by omega) (show (D:ℤ)<2*(b:ℤ)+1 by omega) row wrap inj
      omega
    · have block := repeating_orbit_span pp small a d dn v (fun i hi => by
        have h : (v i:ℤ) ≤ D := (row.2.2.1 i hi).2
        exact_mod_cast h) cast inj
      exact proper.not_ge block
end CyclicDiameter

namespace CyclicDiameter
open Finset

/-- An interval shorter than half the modulus preserves midpoint equations.
The representatives of a modular progression therefore form an ordinary row
in one of the two directions. -/
theorem safe_half_diameter {p D k : ℕ} (hk : 2 ≤ k) (small : 2*D < p)
    {A : Finset ℕ} (inside : ∀ x ∈ A, x ≤ D) (free : Free k A) : CyclicFree k p A := by
  let _ : NeZero p := ⟨by omega⟩
  intro a d row
  let v (i : ℕ) := (a+(i:ZMod p)*d).val
  have rep (i : ℕ) : (v i : ZMod p) = a+(i:ZMod p)*d := ZMod.natCast_zmod_val _
  have stays (i : ℕ) (hi : i < k) : v i ∈ A := by
    obtain ⟨x,hx,eq⟩ := mem_image.mp (row i hi)
    have val := congrArg ZMod.val eq
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (show x < p by have := inside x hx; omega)] at val
    change x=v i at val
    exact val ▸ hx
  have cap (i : ℕ) (hi : i < k) : v i ≤ D := inside _ (stays i hi)
  have mid (i : ℕ) (hi : i+2 < k) : v i + v (i+2) = v (i+1) + v (i+1) := by
    have e : ((v i + v (i+2) : ℕ) : ZMod p) = ((v (i+1)+v (i+1) : ℕ) : ZMod p) := by
      push_cast
      simp only [rep,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
      ring
    have val := congrArg ZMod.val e
    have c₀ := cap i (by omega)
    have c₁ := cap (i+1) (by omega)
    have c₂ := cap (i+2) hi
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (show v i+v (i+2)<p by omega),
      Nat.mod_eq_of_lt (show v (i+1)+v (i+1)<p by omega)] using val
  have affine (i : ℕ) : i<k → (v i:ℤ) = v 0 + (i:ℤ)*((v 1:ℤ)-v 0) := by
    induction i using Nat.twoStepInduction with
    | zero => simp
    | one => intro _; push_cast; ring
    | more i h₀ h₁ =>
      intro hi
      have e : (v i:ℤ)+v (i+2)=v (i+1)+v (i+1) := by exact_mod_cast mid i hi
      specialize h₀ (by omega)
      specialize h₁ (by omega)
      push_cast at h₁ ⊢
      nlinarith
  have same : v 1=v 0 := by
    rcases le_total (v 0) (v 1) with up|down
    · have h := free (v 0) (v 1-v 0) (by
        intro i hi
        have eq : v i=v 0+i*(v 1-v 0) := by
          apply Int.ofNat_inj.mp
          push_cast [Nat.cast_sub up]
          exact affine i hi
        rw [←eq]
        exact stays i hi)
      omega
    · have h := free (v (k-1)) (v 0-v 1) (by
        intro i hi
        have f := affine (k-1-i) (by omega)
        have g := affine (k-1) (by omega)
        have eq : v (k-1-i)=v (k-1)+i*(v 0-v 1) := by
          apply Int.ofNat_inj.mp
          push_cast [Nat.cast_sub down]
          push_cast [Nat.cast_sub (show i ≤ k-1 by omega),Nat.cast_sub (show 1 ≤ k by omega)] at f g
          nlinarith
        rw [←eq]
        exact stays _ (by omega))
      omega
  have eq := congrArg (fun x : ℕ => (x : ZMod p)) same
  simpa only [rep,Nat.cast_zero,Nat.cast_one,zero_mul,one_mul,add_zero,add_eq_left] using eq

/-- For modulus 2m, a pair of opposite residues supplies a cyclic progression
of every length. The minimal unsafe diameter is m for k ≥ 3. -/
theorem threshold_even {m k D : ℕ} (hm : 0 < m) (hk : 3 ≤ k) :
    (∀ A : Finset ℕ, (∀ x ∈ A, x ≤ D) → Free k A → CyclicFree k (2*m) A) ↔ D < m := by
  let _ : NeZero (2*m) := ⟨by omega⟩
  constructor
  · intro safe
    by_contra! large
    let A : Finset ℕ := {0,m}
    have inc (x : ℕ) (hx : x ∈ A) : x ≤ D := by
      simp only [A,mem_insert,mem_singleton] at hx
      omega
    have free : Free k A := by
      intro a d row
      have a₀ := row 0 (by omega)
      have a₁ := row 1 (by omega)
      have a₂ := row 2 (by omega)
      simp only [A,mem_insert,mem_singleton,Nat.zero_mul,Nat.add_zero,Nat.one_mul] at a₀ a₁ a₂
      omega
    have twice : (m:ZMod (2*m)) + m=0 := by
      calc
        _ = ((2*m : ℕ) : ZMod (2*m)) := by push_cast; ring
        _ = 0 := ZMod.natCast_self _
    have orbit (i : ℕ) : (i:ZMod (2*m))*m=0 ∨ (i:ZMod (2*m))*m=m := by
      induction i with
      | zero => simp
      | succ i ih =>
        push_cast
        rw [add_mul,one_mul]
        rcases ih with h|h
        · exact Or.inr (by rw [h,zero_add])
        · exact Or.inl (by rw [h,twice])
    have zero := safe A inc free 0 m (by
      intro i _
      rw [zero_add]
      rcases orbit i with h|h
      · exact mem_image.mpr ⟨0,by simp [A],by simpa using h.symm⟩
      · exact mem_image.mpr ⟨m,by simp [A],h.symm⟩)
    have val := congrArg ZMod.val zero
    simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (show m < 2*m by omega),ZMod.val_zero] at val
    omega
  · intro small A inc free
    exact safe_half_diameter (by omega) (by omega) inc free

end CyclicDiameter

namespace CyclicDiameter
open Finset

/-- Least unsafe diameter when the modulus is at least two. -/
def modulusThreshold (p k : ℕ) : ℕ :=
  if Even p then p/2
  else if p.Prime then criticalDiameter p k
  else min (p/2+(k-1)/2) (p-p/p.minFac)

/-- Universal direct preservation of k-term progression-freeness for every positive modulus. -/
theorem all_moduli_classification {p k D : ℕ} (pos : 0<p) (hk : 4≤k) :
    (∀ A : Finset ℕ, (∀ x∈A, x≤D) → Free k A → CyclicFree k p A) ↔
      p=1 ∨ D<modulusThreshold p k := by
  by_cases single : p=1
  · subst p
    constructor
    · intro _; exact Or.inl rfl
    · intro _ A _ _ a d _; exact Subsingleton.elim d 0
  · rw [or_iff_right single]
    by_cases even : Even p
    · obtain ⟨m,hm⟩ := even
      have pdef : p=2*m := by omega
      have mpos : 0<m := by omega
      have half : p/2=m := by omega
      rw [modulusThreshold,if_pos (show Even p from ⟨m,hm⟩),half,pdef]
      exact threshold_even mpos (by omega)
    · by_cases prime : p.Prime
      · rw [modulusThreshold,if_neg even,if_pos prime]; exact prime_classification prime hk
      · obtain ⟨b,hb⟩ := (Nat.not_even_iff_odd.1 even)
        have pdef : p=2*b+1 := by omega
        have bpos : 0<b := by omega
        have half : p/2=b := by omega
        rw [modulusThreshold,if_neg even,if_neg prime,half,pdef]
        exact odd_composite_threshold bpos (pdef ▸ prime) hk

theorem all_moduli_first_counterexample {p k : ℕ} (hp : 2≤p) (hk : 4≤k) :
    ∃ A : Finset ℕ, (∀ x∈A, x≤modulusThreshold p k) ∧ Free k A ∧ ¬CyclicFree k p A := by
  classical
  have no := (all_moduli_classification (D:=modulusThreshold p k) (p:=p) (by omega) hk).not.mpr
    (show ¬(p=1 ∨ modulusThreshold p k<modulusThreshold p k) by omega)
  push Not at no
  exact no
end CyclicDiameter

namespace CyclicDiameter
open Finset

/-- The direct image of an integer progression-free set stays free for
lengths zero, one and two, for every modulus and arbitrary diameter. -/
theorem safe_short {p k : ℕ} (hk : k ≤ 2) {A : Finset ℕ} (free : Free k A) :
    CyclicFree k p A := by
  intro a d row
  interval_cases k
  · exact False.elim (Nat.one_ne_zero (free 0 1 (fun i hi => by omega)))
  · obtain ⟨x,hx,_⟩ := mem_image.mp (row 0 (by decide))
    exact False.elim (Nat.one_ne_zero (free x 1 (by
      intro i hi
      have eq : i=0 := by omega
      simpa [eq] using hx)))
  · obtain ⟨x,hx,ex⟩ := mem_image.mp (row 0 (by decide))
    obtain ⟨y,hy,ey⟩ := mem_image.mp (row 1 (by decide))
    have unique (u v : ℕ) (hu : u ∈ A) (hv : v ∈ A) (inc : u ≤ v) : u=v := by
      have h := free u (v-u) (by
        intro i hi
        interval_cases i
        · simpa using hu
        · simpa [Nat.add_sub_of_le inc] using hv)
      omega
    have eq : x=y := (le_total x y).elim (unique x y hx hy) (fun h => (unique y x hy hx h).symm)
    subst y
    simp only [Nat.cast_zero,zero_mul,add_zero] at ex
    simp only [Nat.cast_one,one_mul] at ey
    exact add_eq_left.mp (ey.symm.trans ex)

private def oddTriple (b : ℕ) : Finset ℕ := {0,b,b+1}

/-- At odd moduli p=2b+1≥5, length three first fails at diameter b+1. -/
theorem threshold_three_odd {b D : ℕ} (hb : 2 ≤ b) :
    (∀ A : Finset ℕ, (∀ x ∈ A, x ≤ D) → Free 3 A → CyclicFree 3 (2*b+1) A) ↔ D < b+1 := by
  let _ : NeZero (2*b+1) := ⟨by omega⟩
  constructor
  · intro safe
    by_contra! large
    have inc : ∀ x ∈ oddTriple b, x ≤ D := by
      intro x hx
      simp only [oddTriple,mem_insert,mem_singleton] at hx
      omega
    have free : Free 3 (oddTriple b) := by
      intro a d row
      have h₀ := row 0 (by decide)
      have h₁ := row 1 (by decide)
      have h₂ := row 2 (by decide)
      simp only [oddTriple,mem_insert,mem_singleton,Nat.zero_mul,Nat.add_zero,Nat.one_mul] at h₀ h₁ h₂
      omega
    have modulus : 2*(b:ZMod (2*b+1))+1=0 := by exact_mod_cast ZMod.natCast_self (2*b+1)
    have wrap : (b:ZMod (2*b+1))+(b+1)=0 := by linear_combination modulus
    have jump : (b:ZMod (2*b+1))+2*(b+1)=b+1 := by linear_combination modulus
    have zero := safe (oddTriple b) inc free b (b+1) (by
      intro i hi
      interval_cases i
      · exact mem_image.mpr ⟨b,by simp [oddTriple],by simp⟩
      · exact mem_image.mpr ⟨0,by simp [oddTriple],by simpa using wrap.symm⟩
      · exact mem_image.mpr ⟨b+1,by simp [oddTriple],by simpa using jump.symm⟩)
    have eq : ((b+1 : ℕ) : ZMod (2*b+1)) = 0 := by simpa using zero
    have val := congrArg ZMod.val eq
    simp only [ZMod.val_natCast,ZMod.val_zero,Nat.mod_eq_of_lt (show b+1 < 2*b+1 by omega)] at val
    omega
  · intro small A inc free
    exact safe_half_diameter (by decide) (by omega) inc free

private def exceptionalThree : Finset ℕ := {0,1,5}

/-- At modulus three the first unsafe diameter for triples is five. -/
theorem threshold_three_mod_three {D : ℕ} :
    (∀ A : Finset ℕ, (∀ x ∈ A, x ≤ D) → Free 3 A → CyclicFree 3 3 A) ↔ D < 5 := by
  constructor
  · intro safe
    by_contra! large
    have bound (x : ℕ) (hx : x ∈ exceptionalThree) : x ≤ D := by
      simp only [exceptionalThree,mem_insert,mem_singleton] at hx
      omega
    have free : Free 3 exceptionalThree := by
      intro a d row
      have h₀ := row 0 (by decide)
      have h₁ := row 1 (by decide)
      have h₂ := row 2 (by decide)
      simp only [exceptionalThree,mem_insert,mem_singleton,Nat.zero_mul,Nat.add_zero,Nat.one_mul] at h₀ h₁ h₂
      omega
    have bad := safe exceptionalThree bound free 0 1 (by
      intro i hi
      interval_cases i <;> decide)
    exact one_ne_zero bad
  · intro small A inc free a d row
    by_contra nz
    have lift (r : ℕ) (hr : r < 3) : ∃ x ∈ A, x ≤ 4 ∧ x % 3=r := by
      obtain ⟨j,hj,eq⟩ := prime_row_full (by decide : Nat.Prime 3) a d (r : ZMod 3) nz
      obtain ⟨x,hx,e⟩ := mem_image.mp (eq ▸ row j hj)
      refine ⟨x,hx,by have := inc x hx; omega,?_⟩
      simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt hr] using congrArg ZMod.val e
    obtain ⟨x,hx,xb,xr⟩ := lift 0 (by decide)
    obtain ⟨y,hy,yb,yr⟩ := lift 1 (by decide)
    obtain ⟨z,hz,zb,zr⟩ := lift 2 (by decide)
    have ze : z=2 := by omega
    subst z
    have prog {u s : ℕ} (pos : 0 < s) (h₀ : u ∈ A) (h₁ : u+s ∈ A) (h₂ : u+2*s ∈ A) : False := by
      have eq := free u s (by
        intro i hi
        interval_cases i
        · simpa using h₀
        · simpa using h₁
        · simpa using h₂)
      omega
    have xtwo : x=0 ∨ x=3 := by omega
    have ytwo : y=1 ∨ y=4 := by omega
    rcases xtwo with rfl|rfl <;> rcases ytwo with rfl|rfl
    · exact prog (u:=0) (s:=1) (by decide) hx hy hz
    · exact prog (u:=0) (s:=2) (by decide) hx hz hy
    · exact prog (u:=1) (s:=1) (by decide) hy hz hx
    · exact prog (u:=2) (s:=1) (by decide) hz hx hy

end CyclicDiameter

namespace CyclicDiameter
open Finset

/-- First unsafe diameter for every finite case (modulus at least two, length at least three). -/
def exactThreshold (p k : ℕ) : ℕ :=
  if k=3 then if Even p then p/2 else if p=3 then 5 else p/2+1
  else modulusThreshold p k

/-- All lengths and every positive modulus, including the cases of unconditional safety. -/
theorem interval_lifting_iff {p k D : ℕ} (pos : 0<p) :
    (∀ A : Finset ℕ, (∀ x∈A, x≤D) → Free k A → CyclicFree k p A) ↔
      p=1 ∨ k≤2 ∨ D<exactThreshold p k := by
  by_cases short : k≤2
  · exact ⟨fun _ => Or.inr (Or.inl short),fun _ A _ hA => safe_short short hA⟩
  rw [or_iff_right short]
  by_cases four : 4≤k
  · simpa only [exactThreshold,if_neg (show k≠3 by omega)] using (all_moduli_classification (D:=D) pos four)
  have ke : k=3 := by omega
  subst k
  by_cases single : p=1
  · subst p
    constructor
    · intro _; exact Or.inl rfl
    · intro _ A _ _ a d _; exact Subsingleton.elim d 0
  rw [or_iff_right single,exactThreshold,if_pos rfl]
  by_cases even : Even p
  · obtain ⟨m,hm⟩ := even
    have pm : p=2*m := by omega
    have mh : p/2=m := by omega
    rw [if_pos (show Even p from ⟨m,hm⟩),mh,pm]
    exact threshold_even (by omega) (by decide)
  · rw [if_neg even]
    by_cases three : p=3
    · subst p; rw [if_pos rfl]; exact threshold_three_mod_three
    · obtain ⟨b,hb⟩ := Nat.not_even_iff_odd.1 even
      have pm : p=2*b+1 := by omega
      have mh : p/2=b := by omega
      rw [if_neg three,mh,pm]
      exact threshold_three_odd (by omega)

theorem exact_counterexample_all_lengths {p k : ℕ} (hp : 2≤p) (hk : 3≤k) :
    ∃ A : Finset ℕ, (∀ x∈A, x≤exactThreshold p k) ∧ Free k A ∧ ¬CyclicFree k p A := by
  classical
  have bad := (interval_lifting_iff (p:=p) (k:=k) (D:=exactThreshold p k) (by omega)).not.mpr
    (show ¬(p=1 ∨ k≤2 ∨ exactThreshold p k<exactThreshold p k) by omega)
  push Not at bad
  exact bad
end CyclicDiameter

#print axioms CyclicDiameter.repeating_orbit_span
#print axioms CyclicDiameter.subgroup_obstruction
#print axioms CyclicDiameter.odd_composite_threshold
#print axioms CyclicDiameter.safe_half_diameter
#print axioms CyclicDiameter.threshold_even
#print axioms CyclicDiameter.all_moduli_classification
#print axioms CyclicDiameter.all_moduli_first_counterexample
#print axioms CyclicDiameter.safe_short
#print axioms CyclicDiameter.threshold_three_odd
#print axioms CyclicDiameter.threshold_three_mod_three
#print axioms CyclicDiameter.interval_lifting_iff
#print axioms CyclicDiameter.exact_counterexample_all_lengths
