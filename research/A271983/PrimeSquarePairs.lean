import OMAStatements.S_oeis_a271983
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Bits

/-!
# A certified range for the two-preimage totient conjecture

If exactly two natural numbers have a common totient and either the smaller
preimage or that totient is at most 10^1019, they are an odd integer and its
double. For all bounds N, the proof also counts possible exceptions. The
three explicit large divisors, the primality witnesses, and their exact
totients are checked below. See PrimeSquarePairs.md for the argument and
references. The registered statement is imported for context.
-/

/-!
# Prime-square forcing in a two-element Euler totient fiber

The prime substitutions originate in the Carmichael–Klee method and in
A. Schlafly and S. Wagon (1994), DOI 10.1090/S0025-5718-1994-1226815-3. See also K. Ford,
“The distribution of totients” (1998), §7.3, DOI 10.1023/A:1009761909132.
The two-preimage conclusions use the common reduced ratio of the two members.
-/

namespace TotientDefect

/-- The saturated Carmichael–Klee substitution for the prime p is available at x. -/
def Eligible (x p : ℕ) : Prop := (p-1)*(∏ q ∈ (p-1).primeFactors, q) ∣ x

private theorem scale_saturated (a : ℕ) {u : ℕ} (pos : 0<a)
    (all : ∀ q, q.Prime → q ∣ a → q ∣ u) : (a*u).totient = a*u.totient := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases one : a=1
    · simp [one]
    obtain ⟨p,hp,v,hv⟩ := Nat.exists_prime_and_dvd one
    have vpos : 0<v := Nat.pos_of_dvd_of_pos (hv ▸ dvd_mul_left _ _) pos
    have small : v<a := by rw [hv]; simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt vpos
    have pu := all p hp (hv ▸ dvd_mul_right _ _)
    have rest := ih v small vpos (fun q hq qv => all q hq (qv.trans (hv ▸ dvd_mul_left _ _)))
    rw [hv,mul_assoc,Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_of_dvd_right pu _),rest,mul_assoc]

private theorem replace_prime {p u : ℕ} (prime : p.Prime) (absent : ¬p ∣ u)
    (all : ∀ q, q.Prime → q ∣ p-1 → q ∣ u) :
    ((p-1)*u).totient = (p*u).totient := by
  have bigger := prime.two_le
  rw [scale_saturated _ (by omega) all, Nat.totient_mul_of_prime_of_not_dvd prime absent]

/-- If the square of an eligible prime is missing, the only other member of the fiber
is the neighbor obtained by changing an integer factor p to p−1 or the reverse. -/
theorem neighboring_pair {x y p : ℕ} (positive : 0<x)
    (covers : ∀ z : ℕ, z.totient=x.totient → z=x ∨ z=y)
    (prime : p.Prime) (eligible : Eligible x p) (missing : ¬p^2 ∣ x) :
    ∃ t : ℕ, 0<t ∧ ((x=(p-1)*t ∧ y=p*t) ∨ (x=p*t ∧ y=(p-1)*t)) := by
  let r := ∏ q ∈ (p-1).primeFactors, q
  obtain ⟨c,hc⟩ := eligible
  let u := r*c
  have xu : x=(p-1)*u := by simpa only [mul_assoc,r,u] using hc
  have pp := prime.two_le
  have up : 0<u := Nat.pos_of_dvd_of_pos (xu ▸ dvd_mul_left _ _) positive
  have support (q : ℕ) (hq : q.Prime) (d : q ∣ p-1) : q ∣ u := by
    have mem : q ∈ (p-1).primeFactors := Nat.mem_primeFactors.mpr ⟨hq,d,by omega⟩
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem id mem) _
  by_cases div : p ∣ u
  · obtain ⟨v,hv⟩ := div
    let w := (p-1)*v
    have xw : x=p*w := by rw [xu,hv]; dsimp [w]; ring
    have wp : 0<w := Nat.pos_of_dvd_of_pos (xw ▸ dvd_mul_left _ _) positive
    have absent : ¬p ∣ w := fun d => missing (by rw [xw,pow_two]; exact Nat.mul_dvd_mul_left p d)
    have equal := replace_prime prime absent (fun q _ h => dvd_mul_of_dvd_left h v)
    have other := (covers ((p-1)*w) (equal.trans (congrArg Nat.totient xw.symm))).resolve_left (by
      rw [xw]
      intro h
      have := Nat.eq_of_mul_eq_mul_right wp h
      omega)
    exact ⟨w,wp,Or.inr ⟨xw,other.symm⟩⟩
  · have equal := replace_prime prime div support
    have other := (covers (p*u) (equal.symm.trans (congrArg Nat.totient xu.symm))).resolve_left (by
      rw [xu]
      intro h
      have := Nat.eq_of_mul_eq_mul_right up h
      omega)
    exact ⟨u,up,Or.inl ⟨xu,other.symm⟩⟩

private theorem neighboring_parameters {p t : ℕ} (pp : 2≤p) (pos : 0<t) :
    max ((p-1)*t) (p*t) / Nat.gcd ((p-1)*t) (p*t) = p ∧
      min ((p-1)*t) (p*t) + Nat.gcd ((p-1)*t) (p*t) = max ((p-1)*t) (p*t) := by
  have cop : (p-1).Coprime p := (Nat.coprime_self_sub_left (by omega : 1≤p)).mpr (by simp)
  have gcd : Nat.gcd ((p-1)*t) (p*t) = t := by rw [Nat.gcd_mul_right, cop.gcd_eq_one]; simp
  have le := Nat.mul_le_mul_right t (show p-1 ≤ p by omega)
  rw [gcd,max_eq_right le,min_eq_left le,Nat.mul_div_cancel _ pos]
  exact ⟨rfl,by rw [← Nat.succ_mul, show (p-1).succ = p by omega]⟩

/-- The unordered pair determines the only prime whose eligible square can be missing. -/
theorem identified_prime {x y p : ℕ} (positive : 0<x)
    (covers : ∀ z : ℕ, z.totient=x.totient → z=x ∨ z=y)
    (prime : p.Prime) (eligible : Eligible x p) (missing : ¬p^2 ∣ x) :
    max x y / x.gcd y = p ∧ min x y + x.gcd y = max x y := by
  obtain ⟨t,ht,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := neighboring_pair positive covers prime eligible missing
  · exact neighboring_parameters prime.two_le ht
  · rw [max_comm, min_comm, Nat.gcd_comm]
    exact neighboring_parameters prime.two_le ht

/-- Across both members of the fiber, there is at most one possible exception to square forcing. -/
theorem squares_on_both_sides {x y p : ℕ} (xp : 0<x) (yp : 0<y) (same : x.totient=y.totient)
    (covers : ∀ z : ℕ, z.totient=x.totient → z=x ∨ z=y) (prime : p.Prime)
    (other : p ≠ max x y / x.gcd y) :
    (Eligible x p → p^2 ∣ x) ∧ (Eligible y p → p^2 ∣ y) := by
  constructor
  · intro el; by_contra h
    exact other (identified_prime xp covers prime el h).1.symm
  · intro el; by_contra h
    have C (z : ℕ) (ez : z.totient=y.totient) : z=y ∨ z=x := (covers z (ez.trans same.symm)).symm
    have bad := (identified_prime yp C prime el h).1.symm
    exact other (by simpa only [max_comm y x,Nat.gcd_comm y x] using bad)

private theorem eligible_two (x : ℕ) : Eligible x 2 := by
  simp [Eligible, show (2-1 : ℕ)=1 from rfl]

private theorem eligible_three {x : ℕ} (four : 4 ∣ x) : Eligible x 3 := by
  unfold Eligible
  rw [show (3-1 : ℕ)=2 from rfl, Nat.prime_two.primeFactors, Finset.prod_singleton]
  exact four

/-- Outside multiples of 36, the reduced ratio of a two-point fiber is 2:1 or 3:2. -/
theorem outside_ratios {x y : ℕ} (xp : 0 < x)
    (covers : ∀ z : ℕ, z.totient=x.totient → z=x ∨ z=y) (outside : ¬36 ∣ x) :
    max x y = 2 * min x y ∨ 2 * max x y = 3 * min x y := by
  by_cases four : 4 ∣ x
  · have bad (h : 3^2 ∣ x) := outside ((show Nat.Coprime 4 9 by decide).mul_dvd_of_dvd_of_dvd four h)
    obtain ⟨t,_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ :=
      neighboring_pair xp covers (by decide : Nat.Prime 3) (eligible_three four) bad <;>
      right <;> omega
  · obtain ⟨t,_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ :=
      neighboring_pair xp covers (by decide : Nat.Prime 2) (eligible_two x) four <;>
      left <;> omega

theorem gcd_or_ratios {x y : ℕ} (xp : 0 < x) (yp : 0 < y)
    (same : x.totient=y.totient)
    (covers : ∀ z : ℕ, z.totient=x.totient → z=x ∨ z=y) :
    36 ∣ x.gcd y ∨ max x y = 2 * min x y ∨ 2 * max x y = 3 * min x y := by
  by_cases hx : 36 ∣ x
  · by_cases hy : 36 ∣ y
    · exact .inl (Nat.dvd_gcd hx hy)
    · right
      simpa only [max_comm y x,min_comm y x] using
        (outside_ratios yp (fun z h => (covers z (h.trans same.symm)).symm) hy)
  · exact .inr (outside_ratios xp covers hx)

/-- For two even preimages, the 2:1 case is impossible. -/
theorem even_gcd_or_ratio {x y : ℕ} (xp : 0 < x) (yp : 0 < y)
    (evenx : 2 ∣ x) (eveny : 2 ∣ y) (same : x.totient=y.totient)
    (covers : ∀ z : ℕ, z.totient=x.totient → z=x ∨ z=y) :
    36 ∣ x.gcd y ∨ 2 * max x y = 3 * min x y := by
  rcases gcd_or_ratios xp yp same covers with base|double|ratio
  · exact .inl base
  · exfalso
    have impossible {a b : ℕ} (ha : 0 < a) (even : 2 ∣ a)
        (eq : a.totient = b.totient) (h : b = 2*a) : False := by
      rw [h, Nat.totient_mul_of_prime_of_dvd Nat.prime_two even] at eq
      have pos := Nat.totient_pos.mpr ha
      omega
    rcases le_total x y with h|h
    · exact impossible xp evenx same (by simpa only [max_eq_right h, min_eq_left h] using double)
    · exact impossible yp eveny same.symm (by simpa only [max_eq_left h, min_eq_right h] using double)
  · exact .inr ratio

private theorem parameters_removal {x y p : ℕ} (xp : 0<x)
    (covers : ∀ z : ℕ, z.totient=x.totient → z=x ∨ z=y) (prime : p.Prime)
    (px : p ∣ x) (missing : ¬p^2 ∣ x) (supp : ∀ q, q.Prime → q ∣ p-1 → q ∣ x) :
    max x y / x.gcd y = p ∧ min x y + x.gcd y = max x y := by
  obtain ⟨w,rfl⟩ := px
  have wp := Nat.pos_of_dvd_of_pos (dvd_mul_left w p) xp
  have pp := prime.two_le
  have neg : ¬p ∣ w := fun h => missing (by rw [pow_two]; exact Nat.mul_dvd_mul_left p h)
  have support (q : ℕ) (hq : q.Prime) (qd : q ∣ p-1) : q ∣ w := by
    rcases hq.dvd_mul.mp (supp q hq qd) with qp|qw
    · have eq := (Nat.prime_dvd_prime_iff_eq hq prime).mp qp
      subst q
      have := Nat.le_of_dvd (by omega : 0<p-1) qd
      omega
    · exact qw
  have zw := (covers _ (replace_prime prime neg support)).resolve_left (by
    intro h; have := Nat.eq_of_mul_eq_mul_right wp h; omega)
  rw [←zw, max_comm, min_comm, Nat.gcd_comm]
  exact neighboring_parameters pp wp

private theorem twelve_prime_and_index {x y k : ℕ} (xp : 0<x)
    (covers : ∀ z : ℕ, z.totient=x.totient → z=x ∨ z=y) (miss3 : ¬27 ∣ x)
    (hb : 36 ∣ x) (cop : k.Coprime 6) (ks : k^2 ∣ x) (prime : (12*k+1).Prime)
    (missing : ¬(12*k+1)^2 ∣ x) : (max x y / x.gcd y = 12*k+1 ∧ min x y + x.gcd y = max x y) ∧ 12*k+1 ∣ x := by
  let p := 12*k+1
  have kp : 0<k := by
    by_contra! hz
    have kz : k=0 := by omega
    rw [kz] at prime
    exact Nat.not_prime_one prime
  have cop36 : (6^2).Coprime (k^2) := (cop.symm.pow_left 2).pow_right 2
  obtain ⟨c,hc⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (show Nat.Coprime 36 (k^2) by simpa using cop36) hb ks
  let u := 2*k*c
  have xu : x = 18*k*u := by dsimp [u]; rw [hc]; ring
  have up := Nat.pos_of_dvd_of_pos (xu ▸ dvd_mul_left _ _) xp
  have pp : 2 ≤ p := prime.two_le
  have support (q : ℕ) (_ : q.Prime) (qd : q ∣ p-1) : q ∣ x := by
    have d : 12*k ∣ x := ⟨3*k*c, by rw [hc]; ring⟩
    exact (show q ∣ 12*k by simpa [p] using qd).trans d
  by_cases px : p ∣ x
  · exact ⟨parameters_removal xp covers prime px missing support, px⟩
  have pu : ¬p ∣ u := fun h => px (xu ▸ dvd_mul_of_dvd_right h _)
  have eq : x = 9*(2*k*u) := by rw [xu]; ring
  have three : ¬3 ∣ (2*k*u) := by
    rintro ⟨t,ht⟩
    exact miss3 ⟨t,by rw [eq,ht]; ring⟩
  have prime3 : Nat.Prime 3 := by decide
  have cop9 : (3^2).Coprime (2*k*u) := (prime3.coprime_iff_not_dvd.mpr three).pow_left 2
  have eqphi : (p*u).totient=x.totient := by
    rw [eq,Nat.totient_mul (show (9:ℕ).Coprime (2*k*u) by simpa using cop9),
      Nat.totient_mul_of_prime_of_not_dvd prime pu,show Nat.totient 9=6 from by decide,
      scale_saturated (2*k) (by positivity) (fun _ _ h => dvd_mul_of_dvd_left h c)]
    dsimp [p]
    dsimp [u]
    ring
  have yu : p*u = y := (covers _ eqphi).resolve_left (fun h => px (h ▸ dvd_mul_right _ _))
  have yp : 0 < y := by rw [←yu]; exact Nat.mul_pos prime.pos up
  have ys : y.totient = x.totient := by rw [←yu]; exact eqphi
  have notthree : ¬3 ∣ y := by
    rw [←yu]
    intro hy
    rcases prime3.dvd_mul.mp hy with hy|hy
    · dsimp [p] at hy
      omega
    · exact three (dvd_mul_of_dvd_right hy _)
  have ratio := outside_ratios yp (fun z h => (covers z (h.trans ys)).symm)
    (fun div => notthree (dvd_trans (by decide : 3 ∣ 36) div))
  have small : y ≤ x := by
    rw [xu,←yu]
    exact Nat.mul_le_mul_right u (show p ≤ 18*k by dsimp [p]; omega)
  rw [max_eq_right small, min_eq_left small] at ratio
  have close : 2*x < 3*y := by rw [xu,←yu]; dsimp [p]; nlinarith
  omega

/-- The same prime is excluded on either side for both ordinary saturation and
the 12k+1 substitution in the exact 3-adic valuation-two branch. -/
def Available (x p : ℕ) : Prop :=
  Eligible x p ∨ ∃ k, p=12*k+1 ∧ ¬27 ∣ x ∧ 36 ∣ x ∧ k.Coprime 6 ∧ k^2 ∣ x

theorem eligible_six {x k : ℕ} (hb : 36 ∣ x) (cop : k.Coprime 6) (hs : k^2 ∣ x) :
    Eligible x (6*k+1) := by
  change (6*k) * (∏ q ∈ (6*k).primeFactors, q) ∣ x
  calc
    _ ∣ (6*k) * (6*k) := Nat.mul_dvd_mul_left _ (6*k).prod_primeFactors_dvd
    _ = 36 * k^2 := by ring
    _ ∣ x := (cop.symm.pow 2 2).mul_dvd_of_dvd_of_dvd hb hs

theorem eligible_eighteen {x k : ℕ} (hb : 36 ∣ x) (ht : 27 ∣ x)
    (cop : k.Coprime 6) (hs : k^2 ∣ x) : Eligible x (18*k+1) := by
  have hk : k ≠ 0 := by rintro rfl; norm_num [Nat.Coprime] at cop
  have same : (18 : ℕ).primeFactors = (6 : ℕ).primeFactors := by
    rw [show (18 : ℕ) = 3*6 by decide, Nat.primeFactors_mul (by decide) (by decide)]
    exact Finset.union_eq_right.mpr (Nat.primeFactors_mono (by decide : 3 ∣ 6) (by decide))
  have rad : (∏ q ∈ (18*k).primeFactors, q) ∣ 6*k := by
    apply (Nat.prod_primeFactors_dvd_iff (Nat.mul_ne_zero (by decide) hk)).2
    rw [Nat.primeFactors_mul (by decide : 18 ≠ 0) hk,
      Nat.primeFactors_mul (by decide : 6 ≠ 0) hk,
      same]
  have hx : 108 ∣ x := Nat.lcm_dvd hb ht
  have hcop : Nat.Coprime 108 (k^2) :=
    Nat.Coprime.of_dvd_left (by decide : 108 ∣ 6^3) (cop.symm.pow 3 2)
  change (18*k) * (∏ q ∈ (18*k).primeFactors, q) ∣ x
  calc
    _ ∣ (18*k) * (6*k) := Nat.mul_dvd_mul_left _ rad
    _ = 108 * k^2 := by ring
    _ ∣ x := hcop.mul_dvd_of_dvd_of_dvd hx hs


/-- The first power of 12k+1 is compulsory, even when it is the only possible
exception to the square rule. This includes 13 on taking k=1. -/
theorem twelve_prime_dvd {x y k : ℕ} (xp : 0<x)
    (covers : ∀ z : ℕ, z.totient=x.totient → z=x ∨ z=y) (miss : ¬27 ∣ x)
    (base : 36 ∣ x) (cop : k.Coprime 6) (ks : k^2 ∣ x) (hp : (12*k+1).Prime) :
    12*k+1 ∣ x := by
  by_cases h : (12*k+1)^2 ∣ x
  · exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans h
  · exact (twelve_prime_and_index xp covers miss base cop ks hp h).2

theorem thirteen_dvd {x y : ℕ} (xp : 0<x)
    (covers : ∀ z : ℕ, z.totient=x.totient → z=x ∨ z=y) (miss : ¬27 ∣ x)
    (base : 36 ∣ x) : 13 ∣ x :=
  twelve_prime_dvd (k:=1) xp covers miss base (by decide) (one_dvd _) (by decide)

/-- A candidate in one of the three classical prime-forcing rules. -/
def ThreeRules (x p : ℕ) : Prop :=
  ∃ k : ℕ, 36 ∣ x ∧ k.Coprime 6 ∧ k^2 ∣ x ∧
    (p=6*k+1 ∨ (p=12*k+1 ∧ ¬27 ∣ x) ∨ (p=18*k+1 ∧ 27 ∣ x))

theorem available_of_three_rules {x p : ℕ} (rule : ThreeRules x p) : Available x p := by
  obtain ⟨k,base,cop,ks,rfl|⟨rfl,miss⟩|⟨rfl,hit⟩⟩ := rule
  · exact .inl (eligible_six base cop ks)
  · exact .inr ⟨k,rfl,miss,base,cop,ks⟩
  · exact .inl (eligible_eighteen base hit cop ks)

/-- A missing eligible square forces both the identified prime and consecutive
reduced preimages. The implication holds on the full saturated rule as well
as all three explicitly parameterized rules. -/
theorem missing_square_ratio {x y p : ℕ} (xp : 0<x)
    (covers : ∀ z : ℕ, z.totient=x.totient → z=x ∨ z=y) (hp : p.Prime)
    (rule : Available x p) (missing : ¬p^2 ∣ x) :
    max x y / x.gcd y = p ∧ min x y + x.gcd y = max x y := by
  rcases rule with eligible|⟨k,rfl,miss,base,cop,ks⟩
  · exact identified_prime xp covers hp eligible missing
  · exact (twelve_prime_and_index xp covers miss base cop ks hp missing).1

theorem three_rules_on_both_sides {x y p : ℕ} (xp : 0 < x) (yp : 0 < y)
    (same : x.totient = y.totient)
    (covers : ∀ z : ℕ, z.totient = x.totient → z = x ∨ z = y) (hp : p.Prime)
    (outside : max x y / x.gcd y ≠ p ∨ min x y + x.gcd y ≠ max x y) :
    (ThreeRules x p → p^2 ∣ x) ∧ (ThreeRules y p → p^2 ∣ y) := by
  have one {a b : ℕ} (ap : 0<a) (C : ∀ z : ℕ, z.totient=a.totient → z=a ∨ z=b)
      (no : max a b / a.gcd b ≠ p ∨ min a b + a.gcd b ≠ max a b)
      (rule : ThreeRules a p) : p^2 ∣ a := by
    by_contra missing
    obtain ⟨id,gap⟩ := missing_square_ratio ap C hp (available_of_three_rules rule) missing
    exact no.elim (· id) (· gap)
  exact ⟨one xp covers outside,
    one yp (fun z h => (covers z (h.trans same.symm)).symm)
      (by simpa only [min_comm y x,max_comm y x,Nat.gcd_comm y x] using outside)⟩

end TotientDefect

namespace TotientDefect

/-- The insertion with p=2k+1 requires only four and the square of odd k. -/
theorem eligible_double {x k : ℕ} (base : 4 ∣ x) (cop : k.Coprime 2) (ks : k^2 ∣ x) :
    Eligible x (2*k+1) := by
  change (2*k) * (∏ q ∈ (2*k).primeFactors, q) ∣ x
  calc
    _ ∣ (2*k) * (2*k) := Nat.mul_dvd_mul_left _ (2*k).prod_primeFactors_dvd
    _ = 4 * k^2 := by ring
    _ ∣ x := (cop.symm.pow 2 2).mul_dvd_of_dvd_of_dvd base ks

/-- The insertion with p=4k+1 requires only eight and the square of odd k. -/
theorem eligible_fourfold {x k : ℕ} (base : 8 ∣ x) (cop : k.Coprime 2) (ks : k^2 ∣ x) :
    Eligible x (4*k+1) := by
  have hk : k ≠ 0 := by rintro rfl; norm_num [Nat.Coprime] at cop
  have eq : (4:ℕ).primeFactors = (2:ℕ).primeFactors := by decide +kernel
  have rad : (∏ q ∈ (4*k).primeFactors, q) ∣ 2*k := by
    apply (Nat.prod_primeFactors_dvd_iff (Nat.mul_ne_zero (by decide) hk)).2
    rw [Nat.primeFactors_mul (by decide : 4 ≠ 0) hk,
      Nat.primeFactors_mul (by decide : 2 ≠ 0) hk, eq]
  change (4*k) * (∏ q ∈ (4*k).primeFactors, q) ∣ x
  calc
    _ ∣ (4*k) * (2*k) := Nat.mul_dvd_mul_left _ rad
    _ = 8 * k^2 := by ring
    _ ∣ x := (cop.symm.pow 3 2).mul_dvd_of_dvd_of_dvd base ks

/-- Both members of an all-even two-element fiber are multiples of four. -/
theorem four_both {x y : ℕ} (xp : 0 < x) (yp : 0 < y)
    (xe : 2 ∣ x) (ye : 2 ∣ y) (same : x.totient = y.totient)
    (covers : ∀ z : ℕ, z.totient=x.totient → z=x ∨ z=y) : 4 ∣ x ∧ 4 ∣ y := by
  have forbid {a b : ℕ} (ha : 0 < a) (ae : 2 ∣ a) (eq : a.totient = b.totient)
      (twice : b=2*a) : False := by
    rw [twice,Nat.totient_mul_of_prime_of_dvd Nat.prime_two ae] at eq
    have pos := Nat.totient_pos.mpr ha
    omega
  have one {a b : ℕ} (ap : 0 < a) (bp : 0 < b) (ae : 2 ∣ a) (be : 2 ∣ b)
      (eq : a.totient = b.totient) (C : ∀ z : ℕ, z.totient=a.totient → z=a ∨ z=b) :
      4 ∣ a := by
    by_contra miss
    have el : Eligible a 2 := by simp [Eligible, show (2-1:ℕ)=1 from rfl]
    obtain ⟨t,_,⟨at',bt⟩ | ⟨at',bt⟩⟩ := neighboring_pair ap C Nat.prime_two el miss
    · exact forbid ap ae eq (by omega)
    · exact forbid bp be eq.symm (by omega)
  exact ⟨one xp yp xe ye same covers,
    one yp xp ye xe same.symm (fun z h => (covers z (h.trans same.symm)).symm)⟩

/-- A missing odd square gives an even factor p−1 on the smaller side and a
common cofactor divisible by four, so that their product is divisible by eight. -/
theorem eight_from_odd_index {x y p : ℕ} (ord : x ≤ y) (four : 4 ∣ y) (prime : p.Prime)
    (notwo : p ≠ 2) (idx : max x y / x.gcd y = p)
    (gap : min x y + x.gcd y = max x y) : 8 ∣ x := by
  rw [max_eq_right ord] at idx
  rw [min_eq_left ord, max_eq_right ord] at gap
  let t := x.gcd y
  have yt : y = p*t := by
    change y = p * x.gcd y
    rw [←idx, Nat.div_mul_cancel (Nat.gcd_dvd_right x y)]
  have pp := prime.two_le
  obtain ⟨u,hu⟩ := prime.odd_of_ne_two notwo
  have fourcop : Nat.Coprime 4 p :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ p)).pow_left 2
  have dt : 4 ∣ t := fourcop.dvd_of_dvd_mul_left (yt ▸ four)
  obtain ⟨v,hv⟩ := dt
  have pt : x + t = p*t := gap.trans yt
  rw [hu,hv] at pt
  refine ⟨u*v, ?_⟩
  nlinarith only [pt]

end TotientDefect

namespace PairLucas

private def binaryPower (a m : ℕ) : List Bool → ℕ × ℕ
  | [] => (0, 1)
  | b :: bs =>
    let (e, r) := binaryPower a m bs
    if b then (e+e+1, (r*r*a) % m) else (e+e, (r*r) % m)

private theorem binaryPower_correct (a m : ℕ) (bs : List Bool) :
    a ^ (binaryPower a m bs).1 ≡ (binaryPower a m bs).2 [MOD m] := by
  induction bs with
  | nil => simpa [binaryPower] using (Nat.ModEq.refl (n:=m) 1)
  | cons b bs ih =>
    generalize he : binaryPower a m bs = v at *
    obtain ⟨e,r⟩ := v
    change a^e ≡ r [MOD m] at ih
    have reduce {u w : ℕ} (h : u ≡ w [MOD m]) : u ≡ w%m [MOD m] := by
      simpa only [Nat.ModEq,Nat.mod_mod] using h
    cases b
    · simpa [binaryPower,he,pow_add] using reduce (ih.mul ih)
    · simpa [binaryPower,he,pow_add] using reduce ((ih.mul ih).mul (Nat.ModEq.refl a))

/-- Recover all prime divisors from a displayed product of certified primes. -/
theorem prime_factors_of_product (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p) :
    ps.prod.primeFactors = ps.toFinset := by
  have pos (l : List ℕ) (h : ∀ p ∈ l, Nat.Prime p) : 0 < l.prod :=
    List.prod_pos (fun x hx => (h x hx).pos)
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have prime := hp p (by simp)
    have hs : ∀ q ∈ ps, Nat.Prime q := fun q h => hp q (List.mem_cons_of_mem p h)
    simp [Nat.primeFactors_mul prime.ne_zero (pos ps hs).ne',prime.primeFactors,ih hs]

def checkPower (a p n : ℕ) (expected : Bool) : Prop :=
  let v := binaryPower a p n.bits
  v.1 = n ∧ decide (v.2 ≡ 1 [MOD p]) = expected

instance (a p n : ℕ) (b : Bool) : Decidable (checkPower a p n b) := by
  unfold checkPower
  infer_instance

/-- A recursively certified factor list for p−1 and a generator witness
certify primality using the ordinary Lucas criterion. -/
theorem lucas_check (p a : ℕ) (ps : List ℕ) (fac : (p-1).primeFactors = ps.toFinset)
    (hp : 1<p) (ha : checkPower a p (p-1) true)
    (hb : ∀ q ∈ ps, checkPower a p ((p-1)/q) false) : Nat.Prime p := by
  apply lucas_primality p (a : ZMod p)
  · obtain ⟨eqn,yes⟩ := ha
    have h := binaryPower_correct a p (p-1).bits
    rw [eqn] at h
    have eq1 := of_decide_eq_true yes
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h.trans eq1)
  · intro q hq dvd
    have mem : q∈ps := List.mem_toFinset.mp (fac ▸ (Nat.mem_primeFactors.mpr ⟨hq,dvd,by omega⟩))
    obtain ⟨eqn,no⟩ := hb q mem
    have h := binaryPower_correct a p ((p-1)/q).bits
    rw [eqn] at h
    intro bad
    have e : a^((p-1)/q) ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using bad)
    exact (of_decide_eq_false no) (h.symm.trans e)

end PairLucas


namespace PairPrimes

theorem prime2 : Nat.Prime 2 := by decide +kernel
theorem prime3 : Nat.Prime 3 := by decide +kernel
theorem prime7 : Nat.Prime 7 := by decide +kernel
theorem prime13 : Nat.Prime 13 := by decide +kernel
theorem prime19 : Nat.Prime 19 := by decide +kernel
theorem prime43 : Nat.Prime 43 := by decide +kernel
theorem prime79 : Nat.Prime 79 := by decide +kernel
theorem prime127 : Nat.Prime 127 := by decide +kernel
theorem prime157 : Nat.Prime 157 := by decide +kernel
theorem prime547 : Nat.Prime 547 := by
  have h := PairLucas.prime_factors_of_product [2, 3, 7, 13] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime7,(List.forall_mem_cons.mpr ⟨prime13,(by simp)⟩)⟩)⟩)⟩)
  have fac : ([2, 3, 7, 13] : List ℕ).prod = 547-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 547 2 [2, 3, 7, 13] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime1093 : Nat.Prime 1093 := by
  have h := PairLucas.prime_factors_of_product [2, 2, 3, 7, 13] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime7,(List.forall_mem_cons.mpr ⟨prime13,(by simp)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 2, 3, 7, 13] : List ℕ).prod = 1093-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 1093 5 [2, 2, 3, 7, 13] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime2287 : Nat.Prime 2287 := by
  have h := PairLucas.prime_factors_of_product [2, 3, 3, 127] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime127,(by simp)⟩)⟩)⟩)⟩)
  have fac : ([2, 3, 3, 127] : List ℕ).prod = 2287-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 2287 19 [2, 3, 3, 127] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime3613 : Nat.Prime 3613 := by
  have h := PairLucas.prime_factors_of_product [2, 2, 3, 7, 43] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime7,(List.forall_mem_cons.mpr ⟨prime43,(by simp)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 2, 3, 7, 43] : List ℕ).prod = 3613-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 3613 2 [2, 2, 3, 7, 43] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime4903 : Nat.Prime 4903 := by
  have h := PairLucas.prime_factors_of_product [2, 3, 19, 43] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime19,(List.forall_mem_cons.mpr ⟨prime43,(by simp)⟩)⟩)⟩)⟩)
  have fac : ([2, 3, 19, 43] : List ℕ).prod = 4903-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 4903 3 [2, 3, 19, 43] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime5419 : Nat.Prime 5419 := by
  have h := PairLucas.prime_factors_of_product [2, 3, 3, 7, 43] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime7,(List.forall_mem_cons.mpr ⟨prime43,(by simp)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 3, 3, 7, 43] : List ℕ).prod = 5419-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 5419 3 [2, 3, 3, 7, 43] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime6709 : Nat.Prime 6709 := by
  have h := PairLucas.prime_factors_of_product [2, 2, 3, 13, 43] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime13,(List.forall_mem_cons.mpr ⟨prime43,(by simp)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 2, 3, 13, 43] : List ℕ).prod = 6709-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 6709 2 [2, 2, 3, 13, 43] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime14479 : Nat.Prime 14479 := by
  have h := PairLucas.prime_factors_of_product [2, 3, 19, 127] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime19,(List.forall_mem_cons.mpr ⟨prime127,(by simp)⟩)⟩)⟩)⟩)
  have fac : ([2, 3, 19, 127] : List ℕ).prod = 14479-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 14479 3 [2, 3, 19, 127] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime46957 : Nat.Prime 46957 := by
  have h := PairLucas.prime_factors_of_product [2, 2, 3, 7, 13, 43] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime7,(List.forall_mem_cons.mpr ⟨prime13,(List.forall_mem_cons.mpr ⟨prime43,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 2, 3, 7, 13, 43] : List ℕ).prod = 46957-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 46957 5 [2, 2, 3, 7, 13, 43] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime98299 : Nat.Prime 98299 := by
  have h := PairLucas.prime_factors_of_product [2, 3, 3, 43, 127] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime43,(List.forall_mem_cons.mpr ⟨prime127,(by simp)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 3, 3, 43, 127] : List ℕ).prod = 98299-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 98299 2 [2, 3, 3, 43, 127] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime101347 : Nat.Prime 101347 := by
  have h := PairLucas.prime_factors_of_product [2, 3, 7, 19, 127] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime7,(List.forall_mem_cons.mpr ⟨prime19,(List.forall_mem_cons.mpr ⟨prime127,(by simp)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 3, 7, 19, 127] : List ℕ).prod = 101347-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 101347 2 [2, 3, 7, 19, 127] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime303493 : Nat.Prime 303493 := by
  have h := PairLucas.prime_factors_of_product [2, 2, 3, 7, 3613] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime7,(List.forall_mem_cons.mpr ⟨prime3613,(by simp)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 2, 3, 7, 3613] : List ℕ).prod = 303493-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 303493 5 [2, 2, 3, 7, 3613] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime304039 : Nat.Prime 304039 := by
  have h := PairLucas.prime_factors_of_product [2, 3, 3, 7, 19, 127] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime7,(List.forall_mem_cons.mpr ⟨prime19,(List.forall_mem_cons.mpr ⟨prime127,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 3, 3, 7, 19, 127] : List ℕ).prod = 304039-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 304039 3 [2, 3, 3, 7, 19, 127] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime617767 : Nat.Prime 617767 := by
  have h := PairLucas.prime_factors_of_product [2, 3, 19, 5419] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime19,(List.forall_mem_cons.mpr ⟨prime5419,(by simp)⟩)⟩)⟩)⟩)
  have fac : ([2, 3, 19, 5419] : List ℕ).prod = 617767-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 617767 3 [2, 3, 19, 5419] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime12118003 : Nat.Prime 12118003 := by
  have h := PairLucas.prime_factors_of_product [2, 3, 13, 43, 3613] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime13,(List.forall_mem_cons.mpr ⟨prime43,(List.forall_mem_cons.mpr ⟨prime3613,(by simp)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 3, 13, 43, 3613] : List ℕ).prod = 12118003-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 12118003 5 [2, 3, 13, 43, 3613] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime56739825819987904059035875856149 : Nat.Prime 56739825819987904059035875856149 := by
  have h := PairLucas.prime_factors_of_product [2, 2, 3, 13, 43, 79, 157, 1093, 3613, 46957, 303493, 12118003] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime13,(List.forall_mem_cons.mpr ⟨prime43,(List.forall_mem_cons.mpr ⟨prime79,(List.forall_mem_cons.mpr ⟨prime157,(List.forall_mem_cons.mpr ⟨prime1093,(List.forall_mem_cons.mpr ⟨prime3613,(List.forall_mem_cons.mpr ⟨prime46957,(List.forall_mem_cons.mpr ⟨prime303493,(List.forall_mem_cons.mpr ⟨prime12118003,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 2, 3, 13, 43, 79, 157, 1093, 3613, 46957, 303493, 12118003] : List ℕ).prod = 56739825819987904059035875856149-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 56739825819987904059035875856149 2 [2, 2, 3, 13, 43, 79, 157, 1093, 3613, 46957, 303493, 12118003] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime120281850455994959752320782994877 : Nat.Prime 120281850455994959752320782994877 := by
  have h := PairLucas.prime_factors_of_product [2, 2, 3, 7, 13, 43, 79, 157, 547, 1093, 3613, 6709, 46957, 303493] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime7,(List.forall_mem_cons.mpr ⟨prime13,(List.forall_mem_cons.mpr ⟨prime43,(List.forall_mem_cons.mpr ⟨prime79,(List.forall_mem_cons.mpr ⟨prime157,(List.forall_mem_cons.mpr ⟨prime547,(List.forall_mem_cons.mpr ⟨prime1093,(List.forall_mem_cons.mpr ⟨prime3613,(List.forall_mem_cons.mpr ⟨prime6709,(List.forall_mem_cons.mpr ⟨prime46957,(List.forall_mem_cons.mpr ⟨prime303493,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 2, 3, 7, 13, 43, 79, 157, 547, 1093, 3613, 6709, 46957, 303493] : List ℕ).prod = 120281850455994959752320782994877-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 120281850455994959752320782994877 5 [2, 2, 3, 7, 13, 43, 79, 157, 547, 1093, 3613, 6709, 46957, 303493] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime184549569863135066324678230069147 : Nat.Prime 184549569863135066324678230069147 := by
  have h := PairLucas.prime_factors_of_product [2, 3, 7, 13, 43, 79, 157, 547, 6709, 46957, 303493, 12118003] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime7,(List.forall_mem_cons.mpr ⟨prime13,(List.forall_mem_cons.mpr ⟨prime43,(List.forall_mem_cons.mpr ⟨prime79,(List.forall_mem_cons.mpr ⟨prime157,(List.forall_mem_cons.mpr ⟨prime547,(List.forall_mem_cons.mpr ⟨prime6709,(List.forall_mem_cons.mpr ⟨prime46957,(List.forall_mem_cons.mpr ⟨prime303493,(List.forall_mem_cons.mpr ⟨prime12118003,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 3, 7, 13, 43, 79, 157, 547, 6709, 46957, 303493, 12118003] : List ℕ).prod = 184549569863135066324678230069147-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 184549569863135066324678230069147 2 [2, 3, 7, 13, 43, 79, 157, 547, 6709, 46957, 303493, 12118003] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime360845581145629029504245626950943 : Nat.Prime 360845581145629029504245626950943 := by
  have h := PairLucas.prime_factors_of_product [2, 3, 7, 79, 157, 547, 1093, 6709, 46957, 303493, 12118003] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime7,(List.forall_mem_cons.mpr ⟨prime79,(List.forall_mem_cons.mpr ⟨prime157,(List.forall_mem_cons.mpr ⟨prime547,(List.forall_mem_cons.mpr ⟨prime1093,(List.forall_mem_cons.mpr ⟨prime6709,(List.forall_mem_cons.mpr ⟨prime46957,(List.forall_mem_cons.mpr ⟨prime303493,(List.forall_mem_cons.mpr ⟨prime12118003,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 3, 7, 79, 157, 547, 1093, 6709, 46957, 303493, 12118003] : List ℕ).prod = 360845581145629029504245626950943-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 360845581145629029504245626950943 5 [2, 3, 7, 79, 157, 547, 1093, 6709, 46957, 303493, 12118003] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime369435925317577541457299485375093 : Nat.Prime 369435925317577541457299485375093 := by
  have h := PairLucas.prime_factors_of_product [2, 2, 3, 7, 43, 79, 157, 547, 1093, 3613, 6709, 46957, 12118003] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime7,(List.forall_mem_cons.mpr ⟨prime43,(List.forall_mem_cons.mpr ⟨prime79,(List.forall_mem_cons.mpr ⟨prime157,(List.forall_mem_cons.mpr ⟨prime547,(List.forall_mem_cons.mpr ⟨prime1093,(List.forall_mem_cons.mpr ⟨prime3613,(List.forall_mem_cons.mpr ⟨prime6709,(List.forall_mem_cons.mpr ⟨prime46957,(List.forall_mem_cons.mpr ⟨prime12118003,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 2, 3, 7, 43, 79, 157, 547, 1093, 3613, 6709, 46957, 12118003] : List ℕ).prod = 369435925317577541457299485375093-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 369435925317577541457299485375093 19 [2, 2, 3, 7, 43, 79, 157, 547, 1093, 3613, 6709, 46957, 12118003] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime388652581511151493098476509218589 : Nat.Prime 388652581511151493098476509218589 := by
  have h := PairLucas.prime_factors_of_product [2, 2, 3, 7, 79, 157, 547, 1093, 3613, 46957, 303493, 12118003] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime7,(List.forall_mem_cons.mpr ⟨prime79,(List.forall_mem_cons.mpr ⟨prime157,(List.forall_mem_cons.mpr ⟨prime547,(List.forall_mem_cons.mpr ⟨prime1093,(List.forall_mem_cons.mpr ⟨prime3613,(List.forall_mem_cons.mpr ⟨prime46957,(List.forall_mem_cons.mpr ⟨prime303493,(List.forall_mem_cons.mpr ⟨prime12118003,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 2, 3, 7, 79, 157, 547, 1093, 3613, 46957, 303493, 12118003] : List ℕ).prod = 388652581511151493098476509218589-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 388652581511151493098476509218589 6 [2, 2, 3, 7, 79, 157, 547, 1093, 3613, 46957, 303493, 12118003] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime2411492209459338136097875027992133 : Nat.Prime 2411492209459338136097875027992133 := by
  have h := PairLucas.prime_factors_of_product [2, 2, 3, 13, 43, 157, 547, 3613, 6709, 46957, 303493, 12118003] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime13,(List.forall_mem_cons.mpr ⟨prime43,(List.forall_mem_cons.mpr ⟨prime157,(List.forall_mem_cons.mpr ⟨prime547,(List.forall_mem_cons.mpr ⟨prime3613,(List.forall_mem_cons.mpr ⟨prime6709,(List.forall_mem_cons.mpr ⟨prime46957,(List.forall_mem_cons.mpr ⟨prime303493,(List.forall_mem_cons.mpr ⟨prime12118003,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 2, 3, 13, 43, 157, 547, 3613, 6709, 46957, 303493, 12118003] : List ℕ).prod = 2411492209459338136097875027992133-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 2411492209459338136097875027992133 11 [2, 2, 3, 13, 43, 157, 547, 3613, 6709, 46957, 303493, 12118003] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime4430415919704365412830979702590197 : Nat.Prime 4430415919704365412830979702590197 := by
  have h := PairLucas.prime_factors_of_product [2, 2, 3, 13, 79, 157, 547, 3613, 6709, 46957, 303493, 12118003] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime13,(List.forall_mem_cons.mpr ⟨prime79,(List.forall_mem_cons.mpr ⟨prime157,(List.forall_mem_cons.mpr ⟨prime547,(List.forall_mem_cons.mpr ⟨prime3613,(List.forall_mem_cons.mpr ⟨prime6709,(List.forall_mem_cons.mpr ⟨prime46957,(List.forall_mem_cons.mpr ⟨prime303493,(List.forall_mem_cons.mpr ⟨prime12118003,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 2, 3, 13, 79, 157, 547, 3613, 6709, 46957, 303493, 12118003] : List ℕ).prod = 4430415919704365412830979702590197-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 4430415919704365412830979702590197 2 [2, 2, 3, 13, 79, 157, 547, 3613, 6709, 46957, 303493, 12118003] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime4434378640249280619239798433503773 : Nat.Prime 4434378640249280619239798433503773 := by
  have h := PairLucas.prime_factors_of_product [2, 2, 3, 13, 43, 79, 157, 547, 1093, 3613, 6709, 303493, 12118003] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime13,(List.forall_mem_cons.mpr ⟨prime43,(List.forall_mem_cons.mpr ⟨prime79,(List.forall_mem_cons.mpr ⟨prime157,(List.forall_mem_cons.mpr ⟨prime547,(List.forall_mem_cons.mpr ⟨prime1093,(List.forall_mem_cons.mpr ⟨prime3613,(List.forall_mem_cons.mpr ⟨prime6709,(List.forall_mem_cons.mpr ⟨prime303493,(List.forall_mem_cons.mpr ⟨prime12118003,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 2, 3, 13, 43, 79, 157, 547, 1093, 3613, 6709, 303493, 12118003] : List ℕ).prod = 4434378640249280619239798433503773-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 4434378640249280619239798433503773 5 [2, 2, 3, 13, 43, 79, 157, 547, 1093, 3613, 6709, 303493, 12118003] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime5077898000961363149246511915945679 : Nat.Prime 5077898000961363149246511915945679 := by
  have h := PairLucas.prime_factors_of_product [2, 3, 7, 19, 43, 127, 4903, 5419, 14479, 98299, 101347, 304039] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime7,(List.forall_mem_cons.mpr ⟨prime19,(List.forall_mem_cons.mpr ⟨prime43,(List.forall_mem_cons.mpr ⟨prime127,(List.forall_mem_cons.mpr ⟨prime4903,(List.forall_mem_cons.mpr ⟨prime5419,(List.forall_mem_cons.mpr ⟨prime14479,(List.forall_mem_cons.mpr ⟨prime98299,(List.forall_mem_cons.mpr ⟨prime101347,(List.forall_mem_cons.mpr ⟨prime304039,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 3, 7, 19, 43, 127, 4903, 5419, 14479, 98299, 101347, 304039] : List ℕ).prod = 5077898000961363149246511915945679-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 5077898000961363149246511915945679 3 [2, 3, 7, 19, 43, 127, 4903, 5419, 14479, 98299, 101347, 304039] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime8356030502489757101617244948199643 : Nat.Prime 8356030502489757101617244948199643 := by
  have h := PairLucas.prime_factors_of_product [2, 3, 7, 43, 79, 157, 547, 1093, 3613, 46957, 303493, 12118003] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime7,(List.forall_mem_cons.mpr ⟨prime43,(List.forall_mem_cons.mpr ⟨prime79,(List.forall_mem_cons.mpr ⟨prime157,(List.forall_mem_cons.mpr ⟨prime547,(List.forall_mem_cons.mpr ⟨prime1093,(List.forall_mem_cons.mpr ⟨prime3613,(List.forall_mem_cons.mpr ⟨prime46957,(List.forall_mem_cons.mpr ⟨prime303493,(List.forall_mem_cons.mpr ⟨prime12118003,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 3, 7, 43, 79, 157, 547, 1093, 3613, 46957, 303493, 12118003] : List ℕ).prod = 8356030502489757101617244948199643-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 8356030502489757101617244948199643 2 [2, 3, 7, 43, 79, 157, 547, 1093, 3613, 46957, 303493, 12118003] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime9381985109786354767110386300724493 : Nat.Prime 9381985109786354767110386300724493 := by
  have h := PairLucas.prime_factors_of_product [2, 2, 3, 7, 13, 79, 157, 547, 1093, 6709, 46957, 303493, 12118003] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime7,(List.forall_mem_cons.mpr ⟨prime13,(List.forall_mem_cons.mpr ⟨prime79,(List.forall_mem_cons.mpr ⟨prime157,(List.forall_mem_cons.mpr ⟨prime547,(List.forall_mem_cons.mpr ⟨prime1093,(List.forall_mem_cons.mpr ⟨prime6709,(List.forall_mem_cons.mpr ⟨prime46957,(List.forall_mem_cons.mpr ⟨prime303493,(List.forall_mem_cons.mpr ⟨prime12118003,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 2, 3, 7, 13, 79, 157, 547, 1093, 6709, 46957, 303493, 12118003] : List ℕ).prod = 9381985109786354767110386300724493-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 9381985109786354767110386300724493 2 [2, 2, 3, 7, 13, 79, 157, 547, 1093, 6709, 46957, 303493, 12118003] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime14667180345286093576766435952749923 : Nat.Prime 14667180345286093576766435952749923 := by
  have h := PairLucas.prime_factors_of_product [2, 3, 3, 7, 19, 43, 127, 2287, 4903, 5419, 98299, 304039, 617767] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime7,(List.forall_mem_cons.mpr ⟨prime19,(List.forall_mem_cons.mpr ⟨prime43,(List.forall_mem_cons.mpr ⟨prime127,(List.forall_mem_cons.mpr ⟨prime2287,(List.forall_mem_cons.mpr ⟨prime4903,(List.forall_mem_cons.mpr ⟨prime5419,(List.forall_mem_cons.mpr ⟨prime98299,(List.forall_mem_cons.mpr ⟨prime304039,(List.forall_mem_cons.mpr ⟨prime617767,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 3, 3, 7, 19, 43, 127, 2287, 4903, 5419, 98299, 304039, 617767] : List ℕ).prod = 14667180345286093576766435952749923-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 14667180345286093576766435952749923 3 [2, 3, 3, 7, 19, 43, 127, 2287, 4903, 5419, 98299, 304039, 617767] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime44637471330223523736590837979281983 : Nat.Prime 44637471330223523736590837979281983 := by
  have h := PairLucas.prime_factors_of_product [2, 3, 3, 7, 19, 127, 5419, 14479, 98299, 101347, 304039, 617767] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime7,(List.forall_mem_cons.mpr ⟨prime19,(List.forall_mem_cons.mpr ⟨prime127,(List.forall_mem_cons.mpr ⟨prime5419,(List.forall_mem_cons.mpr ⟨prime14479,(List.forall_mem_cons.mpr ⟨prime98299,(List.forall_mem_cons.mpr ⟨prime101347,(List.forall_mem_cons.mpr ⟨prime304039,(List.forall_mem_cons.mpr ⟨prime617767,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 3, 3, 7, 19, 127, 5419, 14479, 98299, 101347, 304039, 617767] : List ℕ).prod = 44637471330223523736590837979281983-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 44637471330223523736590837979281983 3 [2, 3, 3, 7, 19, 127, 5419, 14479, 98299, 101347, 304039, 617767] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime78379110417272215440461953312051279 : Nat.Prime 78379110417272215440461953312051279 := by
  have h := PairLucas.prime_factors_of_product [2, 3, 43, 2287, 4903, 14479, 98299, 101347, 304039, 617767] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime43,(List.forall_mem_cons.mpr ⟨prime2287,(List.forall_mem_cons.mpr ⟨prime4903,(List.forall_mem_cons.mpr ⟨prime14479,(List.forall_mem_cons.mpr ⟨prime98299,(List.forall_mem_cons.mpr ⟨prime101347,(List.forall_mem_cons.mpr ⟨prime304039,(List.forall_mem_cons.mpr ⟨prime617767,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 3, 43, 2287, 4903, 14479, 98299, 101347, 304039, 617767] : List ℕ).prod = 78379110417272215440461953312051279-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 78379110417272215440461953312051279 11 [2, 3, 43, 2287, 4903, 14479, 98299, 101347, 304039, 617767] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime82096375219206345679665135708014443 : Nat.Prime 82096375219206345679665135708014443 := by
  have h := PairLucas.prime_factors_of_product [2, 3, 19, 43, 2287, 4903, 5419, 14479, 101347, 304039, 617767] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime19,(List.forall_mem_cons.mpr ⟨prime43,(List.forall_mem_cons.mpr ⟨prime2287,(List.forall_mem_cons.mpr ⟨prime4903,(List.forall_mem_cons.mpr ⟨prime5419,(List.forall_mem_cons.mpr ⟨prime14479,(List.forall_mem_cons.mpr ⟨prime101347,(List.forall_mem_cons.mpr ⟨prime304039,(List.forall_mem_cons.mpr ⟨prime617767,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 3, 19, 43, 2287, 4903, 5419, 14479, 101347, 304039, 617767] : List ℕ).prod = 82096375219206345679665135708014443-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 82096375219206345679665135708014443 2 [2, 3, 19, 43, 2287, 4903, 5419, 14479, 101347, 304039, 617767] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime261950813418014380202859535754160127 : Nat.Prime 261950813418014380202859535754160127 := by
  have h := PairLucas.prime_factors_of_product [2, 3, 3, 43, 127, 2287, 4903, 5419, 14479, 98299, 101347, 304039] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime43,(List.forall_mem_cons.mpr ⟨prime127,(List.forall_mem_cons.mpr ⟨prime2287,(List.forall_mem_cons.mpr ⟨prime4903,(List.forall_mem_cons.mpr ⟨prime5419,(List.forall_mem_cons.mpr ⟨prime14479,(List.forall_mem_cons.mpr ⟨prime98299,(List.forall_mem_cons.mpr ⟨prime101347,(List.forall_mem_cons.mpr ⟨prime304039,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 3, 3, 43, 127, 2287, 4903, 5419, 14479, 98299, 101347, 304039] : List ℕ).prod = 261950813418014380202859535754160127-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 261950813418014380202859535754160127 5 [2, 3, 3, 43, 127, 2287, 4903, 5419, 14479, 98299, 101347, 304039] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime270018673069170913931234520374027767 : Nat.Prime 270018673069170913931234520374027767 := by
  have h := PairLucas.prime_factors_of_product [2, 3, 7, 19, 43, 127, 2287, 14479, 98299, 101347, 304039, 617767] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime7,(List.forall_mem_cons.mpr ⟨prime19,(List.forall_mem_cons.mpr ⟨prime43,(List.forall_mem_cons.mpr ⟨prime127,(List.forall_mem_cons.mpr ⟨prime2287,(List.forall_mem_cons.mpr ⟨prime14479,(List.forall_mem_cons.mpr ⟨prime98299,(List.forall_mem_cons.mpr ⟨prime101347,(List.forall_mem_cons.mpr ⟨prime304039,(List.forall_mem_cons.mpr ⟨prime617767,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 3, 7, 19, 43, 127, 2287, 14479, 98299, 101347, 304039, 617767] : List ℕ).prod = 270018673069170913931234520374027767-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 270018673069170913931234520374027767 3 [2, 3, 7, 19, 43, 127, 2287, 14479, 98299, 101347, 304039, 617767] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime557395016235180539513922446377617163 : Nat.Prime 557395016235180539513922446377617163 := by
  have h := PairLucas.prime_factors_of_product [2, 3, 3, 7, 19, 43, 2287, 4903, 5419, 14479, 98299, 101347, 617767] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime7,(List.forall_mem_cons.mpr ⟨prime19,(List.forall_mem_cons.mpr ⟨prime43,(List.forall_mem_cons.mpr ⟨prime2287,(List.forall_mem_cons.mpr ⟨prime4903,(List.forall_mem_cons.mpr ⟨prime5419,(List.forall_mem_cons.mpr ⟨prime14479,(List.forall_mem_cons.mpr ⟨prime98299,(List.forall_mem_cons.mpr ⟨prime101347,(List.forall_mem_cons.mpr ⟨prime617767,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 3, 3, 7, 19, 43, 2287, 4903, 5419, 14479, 98299, 101347, 617767] : List ℕ).prod = 557395016235180539513922446377617163-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 557395016235180539513922446377617163 12 [2, 3, 3, 7, 19, 43, 2287, 4903, 5419, 14479, 98299, 101347, 617767] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime666777595915506994631062445239824499 : Nat.Prime 666777595915506994631062445239824499 := by
  have h := PairLucas.prime_factors_of_product [2, 3, 7, 13, 43, 79, 157, 547, 3613, 6709, 46957, 303493, 12118003] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime7,(List.forall_mem_cons.mpr ⟨prime13,(List.forall_mem_cons.mpr ⟨prime43,(List.forall_mem_cons.mpr ⟨prime79,(List.forall_mem_cons.mpr ⟨prime157,(List.forall_mem_cons.mpr ⟨prime547,(List.forall_mem_cons.mpr ⟨prime3613,(List.forall_mem_cons.mpr ⟨prime6709,(List.forall_mem_cons.mpr ⟨prime46957,(List.forall_mem_cons.mpr ⟨prime303493,(List.forall_mem_cons.mpr ⟨prime12118003,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 3, 7, 13, 43, 79, 157, 547, 3613, 6709, 46957, 303493, 12118003] : List ℕ).prod = 666777595915506994631062445239824499-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 666777595915506994631062445239824499 2 [2, 3, 7, 13, 43, 79, 157, 547, 3613, 6709, 46957, 303493, 12118003] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime1303735084679157683598839450173753447 : Nat.Prime 1303735084679157683598839450173753447 := by
  have h := PairLucas.prime_factors_of_product [2, 3, 7, 79, 157, 547, 1093, 3613, 6709, 46957, 303493, 12118003] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime7,(List.forall_mem_cons.mpr ⟨prime79,(List.forall_mem_cons.mpr ⟨prime157,(List.forall_mem_cons.mpr ⟨prime547,(List.forall_mem_cons.mpr ⟨prime1093,(List.forall_mem_cons.mpr ⟨prime3613,(List.forall_mem_cons.mpr ⟨prime6709,(List.forall_mem_cons.mpr ⟨prime46957,(List.forall_mem_cons.mpr ⟨prime303493,(List.forall_mem_cons.mpr ⟨prime12118003,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 3, 7, 79, 157, 547, 1093, 3613, 6709, 46957, 303493, 12118003] : List ℕ).prod = 1303735084679157683598839450173753447-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 1303735084679157683598839450173753447 3 [2, 3, 7, 79, 157, 547, 1093, 3613, 6709, 46957, 303493, 12118003] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime3841246187888128489959068718127623103 : Nat.Prime 3841246187888128489959068718127623103 := by
  have h := PairLucas.prime_factors_of_product [2, 3, 7, 43, 127, 2287, 4903, 5419, 14479, 101347, 304039, 617767] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime7,(List.forall_mem_cons.mpr ⟨prime43,(List.forall_mem_cons.mpr ⟨prime127,(List.forall_mem_cons.mpr ⟨prime2287,(List.forall_mem_cons.mpr ⟨prime4903,(List.forall_mem_cons.mpr ⟨prime5419,(List.forall_mem_cons.mpr ⟨prime14479,(List.forall_mem_cons.mpr ⟨prime101347,(List.forall_mem_cons.mpr ⟨prime304039,(List.forall_mem_cons.mpr ⟨prime617767,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 3, 7, 43, 127, 2287, 4903, 5419, 14479, 101347, 304039, 617767] : List ℕ).prod = 3841246187888128489959068718127623103-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 3841246187888128489959068718127623103 3 [2, 3, 7, 43, 127, 2287, 4903, 5419, 14479, 101347, 304039, 617767] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime4641961225067828949883765940427568003 : Nat.Prime 4641961225067828949883765940427568003 := by
  have h := PairLucas.prime_factors_of_product [2, 3, 7, 13, 43, 79, 547, 1093, 3613, 6709, 46957, 303493, 12118003] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime7,(List.forall_mem_cons.mpr ⟨prime13,(List.forall_mem_cons.mpr ⟨prime43,(List.forall_mem_cons.mpr ⟨prime79,(List.forall_mem_cons.mpr ⟨prime547,(List.forall_mem_cons.mpr ⟨prime1093,(List.forall_mem_cons.mpr ⟨prime3613,(List.forall_mem_cons.mpr ⟨prime6709,(List.forall_mem_cons.mpr ⟨prime46957,(List.forall_mem_cons.mpr ⟨prime303493,(List.forall_mem_cons.mpr ⟨prime12118003,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 3, 7, 13, 43, 79, 547, 1093, 3613, 6709, 46957, 303493, 12118003] : List ℕ).prod = 4641961225067828949883765940427568003-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 4641961225067828949883765940427568003 2 [2, 3, 7, 13, 43, 79, 547, 1093, 3613, 6709, 46957, 303493, 12118003] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime34569179684969993621501115918682473139 : Nat.Prime 34569179684969993621501115918682473139 := by
  have h := PairLucas.prime_factors_of_product [2, 3, 3, 7, 19, 127, 2287, 4903, 5419, 98299, 101347, 304039, 617767] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime7,(List.forall_mem_cons.mpr ⟨prime19,(List.forall_mem_cons.mpr ⟨prime127,(List.forall_mem_cons.mpr ⟨prime2287,(List.forall_mem_cons.mpr ⟨prime4903,(List.forall_mem_cons.mpr ⟨prime5419,(List.forall_mem_cons.mpr ⟨prime98299,(List.forall_mem_cons.mpr ⟨prime101347,(List.forall_mem_cons.mpr ⟨prime304039,(List.forall_mem_cons.mpr ⟨prime617767,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 3, 3, 7, 19, 127, 2287, 4903, 5419, 98299, 101347, 304039, 617767] : List ℕ).prod = 34569179684969993621501115918682473139-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 34569179684969993621501115918682473139 3 [2, 3, 3, 7, 19, 127, 2287, 4903, 5419, 98299, 101347, 304039, 617767] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime70758446940448836735802329175443917167 : Nat.Prime 70758446940448836735802329175443917167 := by
  have h := PairLucas.prime_factors_of_product [2, 3, 3, 43, 127, 4903, 5419, 14479, 98299, 101347, 304039, 617767] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime43,(List.forall_mem_cons.mpr ⟨prime127,(List.forall_mem_cons.mpr ⟨prime4903,(List.forall_mem_cons.mpr ⟨prime5419,(List.forall_mem_cons.mpr ⟨prime14479,(List.forall_mem_cons.mpr ⟨prime98299,(List.forall_mem_cons.mpr ⟨prime101347,(List.forall_mem_cons.mpr ⟨prime304039,(List.forall_mem_cons.mpr ⟨prime617767,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 3, 3, 43, 127, 4903, 5419, 14479, 98299, 101347, 304039, 617767] : List ℕ).prod = 70758446940448836735802329175443917167-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 70758446940448836735802329175443917167 3 [2, 3, 3, 43, 127, 4903, 5419, 14479, 98299, 101347, 304039, 617767] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime209033027051691026084765695129550923423 : Nat.Prime 209033027051691026084765695129550923423 := by
  have h := PairLucas.prime_factors_of_product [2, 3, 19, 43, 127, 2287, 5419, 14479, 98299, 101347, 304039, 617767] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime19,(List.forall_mem_cons.mpr ⟨prime43,(List.forall_mem_cons.mpr ⟨prime127,(List.forall_mem_cons.mpr ⟨prime2287,(List.forall_mem_cons.mpr ⟨prime5419,(List.forall_mem_cons.mpr ⟨prime14479,(List.forall_mem_cons.mpr ⟨prime98299,(List.forall_mem_cons.mpr ⟨prime101347,(List.forall_mem_cons.mpr ⟨prime304039,(List.forall_mem_cons.mpr ⟨prime617767,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 3, 19, 43, 127, 2287, 5419, 14479, 98299, 101347, 304039, 617767] : List ℕ).prod = 209033027051691026084765695129550923423-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 209033027051691026084765695129550923423 3 [2, 3, 19, 43, 127, 2287, 5419, 14479, 98299, 101347, 304039, 617767] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime71503878951240076806530665340943361223587 : Nat.Prime 71503878951240076806530665340943361223587 := by
  have h := PairLucas.prime_factors_of_product [2, 3, 3, 19, 127, 2287, 4903, 5419, 14479, 98299, 101347, 304039, 617767] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime3,(List.forall_mem_cons.mpr ⟨prime19,(List.forall_mem_cons.mpr ⟨prime127,(List.forall_mem_cons.mpr ⟨prime2287,(List.forall_mem_cons.mpr ⟨prime4903,(List.forall_mem_cons.mpr ⟨prime5419,(List.forall_mem_cons.mpr ⟨prime14479,(List.forall_mem_cons.mpr ⟨prime98299,(List.forall_mem_cons.mpr ⟨prime101347,(List.forall_mem_cons.mpr ⟨prime304039,(List.forall_mem_cons.mpr ⟨prime617767,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 3, 3, 19, 127, 2287, 4903, 5419, 14479, 98299, 101347, 304039, 617767] : List ℕ).prod = 71503878951240076806530665340943361223587-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 71503878951240076806530665340943361223587 3 [2, 3, 3, 19, 127, 2287, 4903, 5419, 14479, 98299, 101347, 304039, 617767] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime5 : Nat.Prime 5 := by decide +kernel

theorem prime11 : Nat.Prime 11 := by decide +kernel

theorem prime23 : Nat.Prime 23 := by decide +kernel

theorem prime47 : Nat.Prime 47 := by decide +kernel

theorem prime461 : Nat.Prime 461 := by
  have h := PairLucas.prime_factors_of_product [2, 2, 5, 23] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime5,(List.forall_mem_cons.mpr ⟨prime23,(by simp)⟩)⟩)⟩)⟩)
  have fac : ([2, 2, 5, 23] : List ℕ).prod = 461-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 461 2 [2, 2, 5, 23] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime941 : Nat.Prime 941 := by
  have h := PairLucas.prime_factors_of_product [2, 2, 5, 47] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime5,(List.forall_mem_cons.mpr ⟨prime47,(by simp)⟩)⟩)⟩)⟩)
  have fac : ([2, 2, 5, 47] : List ℕ).prod = 941-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 941 2 [2, 2, 5, 47] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime1013 : Nat.Prime 1013 := by
  have h := PairLucas.prime_factors_of_product [2, 2, 11, 23] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime11,(List.forall_mem_cons.mpr ⟨prime23,(by simp)⟩)⟩)⟩)⟩)
  have fac : ([2, 2, 11, 23] : List ℕ).prod = 1013-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 1013 3 [2, 2, 11, 23] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime2027 : Nat.Prime 2027 := by
  have h := PairLucas.prime_factors_of_product [2, 1013] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime1013,(by simp)⟩)⟩)
  have fac : ([2, 1013] : List ℕ).prod = 2027-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 2027 2 [2, 1013] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime2069 : Nat.Prime 2069 := by
  have h := PairLucas.prime_factors_of_product [2, 2, 11, 47] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime11,(List.forall_mem_cons.mpr ⟨prime47,(by simp)⟩)⟩)⟩)⟩)
  have fac : ([2, 2, 11, 47] : List ℕ).prod = 2069-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 2069 2 [2, 2, 11, 47] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime2531 : Nat.Prime 2531 := by
  have h := PairLucas.prime_factors_of_product [2, 5, 11, 23] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime5,(List.forall_mem_cons.mpr ⟨prime11,(List.forall_mem_cons.mpr ⟨prime23,(by simp)⟩)⟩)⟩)⟩)
  have fac : ([2, 5, 11, 23] : List ℕ).prod = 2531-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 2531 2 [2, 5, 11, 23] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime5171 : Nat.Prime 5171 := by
  have h := PairLucas.prime_factors_of_product [2, 5, 11, 47] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime5,(List.forall_mem_cons.mpr ⟨prime11,(List.forall_mem_cons.mpr ⟨prime47,(by simp)⟩)⟩)⟩)⟩)
  have fac : ([2, 5, 11, 47] : List ℕ).prod = 5171-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 5171 2 [2, 5, 11, 47] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime9221 : Nat.Prime 9221 := by
  have h := PairLucas.prime_factors_of_product [2, 2, 5, 461] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime5,(List.forall_mem_cons.mpr ⟨prime461,(by simp)⟩)⟩)⟩)⟩)
  have fac : ([2, 2, 5, 461] : List ℕ).prod = 9221-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 9221 2 [2, 2, 5, 461] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime46256768514003537908309 : Nat.Prime 46256768514003537908309 := by
  have h := PairLucas.prime_factors_of_product [2, 2, 11, 23, 461, 1013, 2027, 2069, 2531, 9221] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime11,(List.forall_mem_cons.mpr ⟨prime23,(List.forall_mem_cons.mpr ⟨prime461,(List.forall_mem_cons.mpr ⟨prime1013,(List.forall_mem_cons.mpr ⟨prime2027,(List.forall_mem_cons.mpr ⟨prime2069,(List.forall_mem_cons.mpr ⟨prime2531,(List.forall_mem_cons.mpr ⟨prime9221,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 2, 11, 23, 461, 1013, 2027, 2069, 2531, 9221] : List ℕ).prod = 46256768514003537908309-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 46256768514003537908309 2 [2, 2, 11, 23, 461, 1013, 2027, 2069, 2531, 9221] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime51331333959807780274661 : Nat.Prime 51331333959807780274661 := by
  have h := PairLucas.prime_factors_of_product [2, 2, 5, 11, 461, 2027, 2069, 2531, 5171, 9221] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime5,(List.forall_mem_cons.mpr ⟨prime11,(List.forall_mem_cons.mpr ⟨prime461,(List.forall_mem_cons.mpr ⟨prime2027,(List.forall_mem_cons.mpr ⟨prime2069,(List.forall_mem_cons.mpr ⟨prime2531,(List.forall_mem_cons.mpr ⟨prime5171,(List.forall_mem_cons.mpr ⟨prime9221,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 2, 5, 11, 461, 2027, 2069, 2531, 5171, 9221] : List ℕ).prod = 51331333959807780274661-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 51331333959807780274661 2 [2, 2, 5, 11, 461, 2027, 2069, 2531, 5171, 9221] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime53684779442127934350911 : Nat.Prime 53684779442127934350911 := by
  have h := PairLucas.prime_factors_of_product [2, 5, 11, 23, 461, 941, 1013, 2069, 2531, 9221] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime5,(List.forall_mem_cons.mpr ⟨prime11,(List.forall_mem_cons.mpr ⟨prime23,(List.forall_mem_cons.mpr ⟨prime461,(List.forall_mem_cons.mpr ⟨prime941,(List.forall_mem_cons.mpr ⟨prime1013,(List.forall_mem_cons.mpr ⟨prime2069,(List.forall_mem_cons.mpr ⟨prime2531,(List.forall_mem_cons.mpr ⟨prime9221,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 5, 11, 23, 461, 941, 1013, 2069, 2531, 9221] : List ℕ).prod = 53684779442127934350911-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 53684779442127934350911 13 [2, 5, 11, 23, 461, 941, 1013, 2069, 2531, 9221] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime87788546889934396561397 : Nat.Prime 87788546889934396561397 := by
  have h := PairLucas.prime_factors_of_product [2, 2, 11, 23, 461, 941, 2027, 2069, 5171, 9221] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime11,(List.forall_mem_cons.mpr ⟨prime23,(List.forall_mem_cons.mpr ⟨prime461,(List.forall_mem_cons.mpr ⟨prime941,(List.forall_mem_cons.mpr ⟨prime2027,(List.forall_mem_cons.mpr ⟨prime2069,(List.forall_mem_cons.mpr ⟨prime5171,(List.forall_mem_cons.mpr ⟨prime9221,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 2, 11, 23, 461, 941, 2027, 2069, 5171, 9221] : List ℕ).prod = 87788546889934396561397-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 87788546889934396561397 2 [2, 2, 11, 23, 461, 941, 2027, 2069, 5171, 9221] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime107422554717861128261891 : Nat.Prime 107422554717861128261891 := by
  have h := PairLucas.prime_factors_of_product [2, 5, 11, 23, 461, 941, 2027, 2069, 2531, 9221] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime5,(List.forall_mem_cons.mpr ⟨prime11,(List.forall_mem_cons.mpr ⟨prime23,(List.forall_mem_cons.mpr ⟨prime461,(List.forall_mem_cons.mpr ⟨prime941,(List.forall_mem_cons.mpr ⟨prime2027,(List.forall_mem_cons.mpr ⟨prime2069,(List.forall_mem_cons.mpr ⟨prime2531,(List.forall_mem_cons.mpr ⟨prime9221,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 5, 11, 23, 461, 941, 2027, 2069, 2531, 9221] : List ℕ).prod = 107422554717861128261891-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 107422554717861128261891 7 [2, 5, 11, 23, 461, 941, 2027, 2069, 2531, 9221] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime110835013450896450223517 : Nat.Prime 110835013450896450223517 := by
  have h := PairLucas.prime_factors_of_product [2, 2, 23, 47, 461, 1013, 2027, 2069, 2531, 5171] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime23,(List.forall_mem_cons.mpr ⟨prime47,(List.forall_mem_cons.mpr ⟨prime461,(List.forall_mem_cons.mpr ⟨prime1013,(List.forall_mem_cons.mpr ⟨prime2027,(List.forall_mem_cons.mpr ⟨prime2069,(List.forall_mem_cons.mpr ⟨prime2531,(List.forall_mem_cons.mpr ⟨prime5171,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 2, 23, 47, 461, 1013, 2027, 2069, 2531, 5171] : List ℕ).prod = 110835013450896450223517-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 110835013450896450223517 2 [2, 2, 23, 47, 461, 1013, 2027, 2069, 2531, 5171] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime223734067395616108319981 : Nat.Prime 223734067395616108319981 := by
  have h := PairLucas.prime_factors_of_product [2, 2, 5, 47, 941, 1013, 2069, 2531, 5171, 9221] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime5,(List.forall_mem_cons.mpr ⟨prime47,(List.forall_mem_cons.mpr ⟨prime941,(List.forall_mem_cons.mpr ⟨prime1013,(List.forall_mem_cons.mpr ⟨prime2069,(List.forall_mem_cons.mpr ⟨prime2531,(List.forall_mem_cons.mpr ⟨prime5171,(List.forall_mem_cons.mpr ⟨prime9221,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 2, 5, 47, 941, 1013, 2069, 2531, 5171, 9221] : List ℕ).prod = 223734067395616108319981-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 223734067395616108319981 2 [2, 2, 5, 47, 941, 1013, 2069, 2531, 5171, 9221] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime224131856136540751736591 : Nat.Prime 224131856136540751736591 := by
  have h := PairLucas.prime_factors_of_product [2, 5, 11, 47, 461, 941, 1013, 2069, 5171, 9221] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime5,(List.forall_mem_cons.mpr ⟨prime11,(List.forall_mem_cons.mpr ⟨prime47,(List.forall_mem_cons.mpr ⟨prime461,(List.forall_mem_cons.mpr ⟨prime941,(List.forall_mem_cons.mpr ⟨prime1013,(List.forall_mem_cons.mpr ⟨prime2069,(List.forall_mem_cons.mpr ⟨prime5171,(List.forall_mem_cons.mpr ⟨prime9221,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 5, 11, 47, 461, 941, 1013, 2069, 5171, 9221] : List ℕ).prod = 224131856136540751736591-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 224131856136540751736591 11 [2, 5, 11, 47, 461, 941, 1013, 2069, 5171, 9221] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime236243222925124043176109 : Nat.Prime 236243222925124043176109 := by
  have h := PairLucas.prime_factors_of_product [2, 2, 11, 47, 461, 1013, 2027, 2531, 5171, 9221] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime11,(List.forall_mem_cons.mpr ⟨prime47,(List.forall_mem_cons.mpr ⟨prime461,(List.forall_mem_cons.mpr ⟨prime1013,(List.forall_mem_cons.mpr ⟨prime2027,(List.forall_mem_cons.mpr ⟨prime2531,(List.forall_mem_cons.mpr ⟨prime5171,(List.forall_mem_cons.mpr ⟨prime9221,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 2, 11, 47, 461, 1013, 2027, 2531, 5171, 9221] : List ℕ).prod = 236243222925124043176109-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 236243222925124043176109 2 [2, 2, 11, 47, 461, 1013, 2027, 2531, 5171, 9221] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime482404013215973911472381 : Nat.Prime 482404013215973911472381 := by
  have h := PairLucas.prime_factors_of_product [2, 2, 5, 461, 941, 1013, 2027, 2069, 2531, 5171] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime5,(List.forall_mem_cons.mpr ⟨prime461,(List.forall_mem_cons.mpr ⟨prime941,(List.forall_mem_cons.mpr ⟨prime1013,(List.forall_mem_cons.mpr ⟨prime2027,(List.forall_mem_cons.mpr ⟨prime2069,(List.forall_mem_cons.mpr ⟨prime2531,(List.forall_mem_cons.mpr ⟨prime5171,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 2, 5, 461, 941, 1013, 2027, 2069, 2531, 5171] : List ℕ).prod = 482404013215973911472381-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 482404013215973911472381 2 [2, 2, 5, 461, 941, 1013, 2027, 2069, 2531, 5171] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime548629992034900603723391 : Nat.Prime 548629992034900603723391 := by
  have h := PairLucas.prime_factors_of_product [2, 5, 11, 47, 461, 941, 2027, 2531, 5171, 9221] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime5,(List.forall_mem_cons.mpr ⟨prime11,(List.forall_mem_cons.mpr ⟨prime47,(List.forall_mem_cons.mpr ⟨prime461,(List.forall_mem_cons.mpr ⟨prime941,(List.forall_mem_cons.mpr ⟨prime2027,(List.forall_mem_cons.mpr ⟨prime2531,(List.forall_mem_cons.mpr ⟨prime5171,(List.forall_mem_cons.mpr ⟨prime9221,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 5, 11, 47, 461, 941, 2027, 2531, 5171, 9221] : List ℕ).prod = 548629992034900603723391-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 548629992034900603723391 11 [2, 5, 11, 47, 461, 941, 2027, 2531, 5171, 9221] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime1205557878376039721413871 : Nat.Prime 1205557878376039721413871 := by
  have h := PairLucas.prime_factors_of_product [2, 5, 11, 47, 941, 1013, 2027, 2531, 5171, 9221] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime5,(List.forall_mem_cons.mpr ⟨prime11,(List.forall_mem_cons.mpr ⟨prime47,(List.forall_mem_cons.mpr ⟨prime941,(List.forall_mem_cons.mpr ⟨prime1013,(List.forall_mem_cons.mpr ⟨prime2027,(List.forall_mem_cons.mpr ⟨prime2531,(List.forall_mem_cons.mpr ⟨prime5171,(List.forall_mem_cons.mpr ⟨prime9221,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 5, 11, 47, 941, 1013, 2027, 2531, 5171, 9221] : List ℕ).prod = 1205557878376039721413871-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 1205557878376039721413871 7 [2, 5, 11, 47, 941, 1013, 2027, 2531, 5171, 9221] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime2829929018821482871888541 : Nat.Prime 2829929018821482871888541 := by
  have h := PairLucas.prime_factors_of_product [2, 2, 5, 11, 23, 47, 461, 941, 1013, 2069, 2531, 5171] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime5,(List.forall_mem_cons.mpr ⟨prime11,(List.forall_mem_cons.mpr ⟨prime23,(List.forall_mem_cons.mpr ⟨prime47,(List.forall_mem_cons.mpr ⟨prime461,(List.forall_mem_cons.mpr ⟨prime941,(List.forall_mem_cons.mpr ⟨prime1013,(List.forall_mem_cons.mpr ⟨prime2069,(List.forall_mem_cons.mpr ⟨prime2531,(List.forall_mem_cons.mpr ⟨prime5171,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 2, 5, 11, 23, 47, 461, 941, 1013, 2069, 2531, 5171] : List ℕ).prod = 2829929018821482871888541-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 2829929018821482871888541 2 [2, 2, 5, 11, 23, 47, 461, 941, 1013, 2069, 2531, 5171] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime25999320650642640709115291 : Nat.Prime 25999320650642640709115291 := by
  have h := PairLucas.prime_factors_of_product [2, 5, 11, 461, 1013, 2027, 2069, 2531, 5171, 9221] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime5,(List.forall_mem_cons.mpr ⟨prime11,(List.forall_mem_cons.mpr ⟨prime461,(List.forall_mem_cons.mpr ⟨prime1013,(List.forall_mem_cons.mpr ⟨prime2027,(List.forall_mem_cons.mpr ⟨prime2069,(List.forall_mem_cons.mpr ⟨prime2531,(List.forall_mem_cons.mpr ⟨prime5171,(List.forall_mem_cons.mpr ⟨prime9221,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 5, 11, 461, 1013, 2027, 2069, 2531, 5171, 9221] : List ℕ).prod = 25999320650642640709115291-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 25999320650642640709115291 2 [2, 5, 11, 461, 1013, 2027, 2069, 2531, 5171, 9221] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime52147873828646779830164279 : Nat.Prime 52147873828646779830164279 := by
  have h := PairLucas.prime_factors_of_product [2, 23, 47, 461, 941, 1013, 2027, 2069, 2531, 5171] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime23,(List.forall_mem_cons.mpr ⟨prime47,(List.forall_mem_cons.mpr ⟨prime461,(List.forall_mem_cons.mpr ⟨prime941,(List.forall_mem_cons.mpr ⟨prime1013,(List.forall_mem_cons.mpr ⟨prime2027,(List.forall_mem_cons.mpr ⟨prime2069,(List.forall_mem_cons.mpr ⟨prime2531,(List.forall_mem_cons.mpr ⟨prime5171,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 23, 47, 461, 941, 1013, 2027, 2069, 2531, 5171] : List ℕ).prod = 52147873828646779830164279-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 52147873828646779830164279 11 [2, 23, 47, 461, 941, 1013, 2027, 2069, 2531, 5171] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime90863054477753620754013587 : Nat.Prime 90863054477753620754013587 := by
  have h := PairLucas.prime_factors_of_product [2, 11, 47, 461, 941, 1013, 2027, 2069, 5171, 9221] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime11,(List.forall_mem_cons.mpr ⟨prime47,(List.forall_mem_cons.mpr ⟨prime461,(List.forall_mem_cons.mpr ⟨prime941,(List.forall_mem_cons.mpr ⟨prime1013,(List.forall_mem_cons.mpr ⟨prime2027,(List.forall_mem_cons.mpr ⟨prime2069,(List.forall_mem_cons.mpr ⟨prime5171,(List.forall_mem_cons.mpr ⟨prime9221,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 11, 47, 461, 941, 1013, 2027, 2069, 5171, 9221] : List ℕ).prod = 90863054477753620754013587-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 90863054477753620754013587 2 [2, 11, 47, 461, 941, 1013, 2027, 2069, 5171, 9221] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime1111524363862708623143588141 : Nat.Prime 1111524363862708623143588141 := by
  have h := PairLucas.prime_factors_of_product [2, 2, 5, 11, 47, 461, 941, 1013, 2027, 2531, 5171, 9221] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime5,(List.forall_mem_cons.mpr ⟨prime11,(List.forall_mem_cons.mpr ⟨prime47,(List.forall_mem_cons.mpr ⟨prime461,(List.forall_mem_cons.mpr ⟨prime941,(List.forall_mem_cons.mpr ⟨prime1013,(List.forall_mem_cons.mpr ⟨prime2027,(List.forall_mem_cons.mpr ⟨prime2531,(List.forall_mem_cons.mpr ⟨prime5171,(List.forall_mem_cons.mpr ⟨prime9221,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 2, 5, 11, 47, 461, 941, 1013, 2027, 2531, 5171, 9221] : List ℕ).prod = 1111524363862708623143588141-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 1111524363862708623143588141 2 [2, 2, 5, 11, 47, 461, 941, 1013, 2027, 2531, 5171, 9221] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime1134555455763169285290618581 : Nat.Prime 1134555455763169285290618581 := by
  have h := PairLucas.prime_factors_of_product [2, 2, 5, 11, 47, 461, 941, 1013, 2069, 2531, 5171, 9221] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime5,(List.forall_mem_cons.mpr ⟨prime11,(List.forall_mem_cons.mpr ⟨prime47,(List.forall_mem_cons.mpr ⟨prime461,(List.forall_mem_cons.mpr ⟨prime941,(List.forall_mem_cons.mpr ⟨prime1013,(List.forall_mem_cons.mpr ⟨prime2069,(List.forall_mem_cons.mpr ⟨prime2531,(List.forall_mem_cons.mpr ⟨prime5171,(List.forall_mem_cons.mpr ⟨prime9221,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 2, 5, 11, 47, 461, 941, 1013, 2069, 2531, 5171, 9221] : List ℕ).prod = 1134555455763169285290618581-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 1134555455763169285290618581 2 [2, 2, 5, 11, 47, 461, 941, 1013, 2069, 2531, 5171, 9221] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime2441229053543855413741354541 : Nat.Prime 2441229053543855413741354541 := by
  have h := PairLucas.prime_factors_of_product [2, 2, 5, 11, 23, 941, 1013, 2027, 2069, 2531, 5171, 9221] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime5,(List.forall_mem_cons.mpr ⟨prime11,(List.forall_mem_cons.mpr ⟨prime23,(List.forall_mem_cons.mpr ⟨prime941,(List.forall_mem_cons.mpr ⟨prime1013,(List.forall_mem_cons.mpr ⟨prime2027,(List.forall_mem_cons.mpr ⟨prime2069,(List.forall_mem_cons.mpr ⟨prime2531,(List.forall_mem_cons.mpr ⟨prime5171,(List.forall_mem_cons.mpr ⟨prime9221,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 2, 5, 11, 23, 941, 1013, 2027, 2069, 2531, 5171, 9221] : List ℕ).prod = 2441229053543855413741354541-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 2441229053543855413741354541 2 [2, 2, 5, 11, 23, 941, 1013, 2027, 2069, 2531, 5171, 9221] h (by decide) (by decide +kernel) (by decide +kernel)

theorem prime26107655430964815029384959931 : Nat.Prime 26107655430964815029384959931 := by
  have h := PairLucas.prime_factors_of_product [2, 5, 11, 23, 47, 461, 941, 2027, 2069, 2531, 5171, 9221] (List.forall_mem_cons.mpr ⟨prime2,(List.forall_mem_cons.mpr ⟨prime5,(List.forall_mem_cons.mpr ⟨prime11,(List.forall_mem_cons.mpr ⟨prime23,(List.forall_mem_cons.mpr ⟨prime47,(List.forall_mem_cons.mpr ⟨prime461,(List.forall_mem_cons.mpr ⟨prime941,(List.forall_mem_cons.mpr ⟨prime2027,(List.forall_mem_cons.mpr ⟨prime2069,(List.forall_mem_cons.mpr ⟨prime2531,(List.forall_mem_cons.mpr ⟨prime5171,(List.forall_mem_cons.mpr ⟨prime9221,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have fac : ([2, 5, 11, 23, 47, 461, 941, 2027, 2069, 2531, 5171, 9221] : List ℕ).prod = 26107655430964815029384959931-1 := by decide +kernel
  rw [fac] at h
  exact PairLucas.lucas_check 26107655430964815029384959931 2 [2, 5, 11, 23, 47, 461, 941, 2027, 2069, 2531, 5171, 9221] h (by decide) (by decide +kernel) (by decide +kernel)

end PairPrimes

/-!
# Three possible divisors of the smaller preimage in an all-even totient pair

The classical primes lie over 0 or 1 modulo 3. If one of their squares fails,
the reduced ratio identifies that prime uniquely and the smaller preimage is
divisible by 8. A third tree uses only primes congruent to 2 modulo 3 and
therefore survives any such failure.
-/

namespace PairRange

open TotientDefect PairPrimes

private def ClassicalReady (x : ℕ) : Prop :=
  ∀ p, p.Prime → p % 3 ≠ 2 → Available x p → p^2 ∣ x

private def FiveReady (x : ℕ) : Prop :=
  ∀ p, p.Prime → p % 3 = 2 → Eligible x p → p^2 ∣ x

private theorem merge_factors {a b c n : ℕ} (mul : a*b=c) (cop : a.Coprime b)
    (da : a ∣ n) (db : b ∣ n) : c ∣ n :=
  mul ▸ cop.mul_dvd_of_dvd_of_dvd da db

private theorem combine_totients {a b c u v r : ℕ} (mul : a*b=c) (cop : a.Coprime b)
    (eq : u*v=r) (ha : a.totient=u) (hb : b.totient=v) : c.totient=r := by
  rw [←mul, Nat.totient_mul cop, ha, hb, eq]

private theorem square_totient {p q r : ℕ} (hp : p.Prime) (sq : p^2=q)
    (value : p*(p-1)=r) : q.totient=r := by
  rw [←sq, Nat.totient_prime_pow_succ hp 1, pow_one, value]

def divisor12 : ℕ := 508052094112639059070587694754755272431041485314043201086038239294943900028247267592852400962467236850116949010636185499445664351805878405992352692910028881506567251622828013464781740704744481414664053342541375956571628386248312907445272634414400937692437999948826000952094551030405965627529623960047048764929628940831376905190844004521302030693359017157009159972029738953724265835550751298848838023823838700322247077418957621504959351785364694721769847522195392234659010337611974541888734554116902182724673774302624768997560077254434732581227536148383049111009051124322123818234086775740617299371753755268953293003070871410625044181726540479555332705937271017249264214602167357205403656790787414865873932871400487094093057176669656573712975074920977666711382486853460616415989357882784262831989346100166276117916404377446205746848570048823211011932543721594794713622844990851295724132869691974066183898308868745444899852700031799478970569382456757059079836708787354555157849911042632073862120700535195084305167969556324

private theorem tree12 {n : ℕ} (four : 4 ∣ n) (ready : ClassicalReady n) (branch : ¬27 ∣ n) : divisor12 ∣ n := by
  have h3 : 9 ∣ n := ready 3 prime3 (by decide) (.inl (by simpa [Eligible, Nat.prime_two.primeFactors] using four))
  have base : 36 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 4 9) four h3
  have h7 : 49 ∣ n :=
    ready 7 prime7 (by decide) (.inl (eligible_six base (k:=1) (by decide +kernel) (one_dvd n)))
  have h43 : 1849 ∣ n :=
    ready 43 prime43 (by decide) (.inl (eligible_six base (k:=7) (by decide +kernel) h7))
  have h13 : 169 ∣ n :=
    ready 13 prime13 (by decide) (.inr ⟨1,rfl,branch,base,by decide +kernel,(one_dvd n)⟩)
  have h3613 : 13053769 ∣ n :=
    ready 3613 prime3613 (by decide) (.inr ⟨301,rfl,branch,base,by decide +kernel,(merge_factors (a:=49) (b:=1849) (by decide +kernel) (by decide +kernel) h7 h43)⟩)
  have h79 : 6241 ∣ n :=
    ready 79 prime79 (by decide) (.inl (eligible_six base (k:=13) (by decide +kernel) h13))
  have h157 : 24649 ∣ n :=
    ready 157 prime157 (by decide) (.inr ⟨13,rfl,branch,base,by decide +kernel,h13⟩)
  have h547 : 299209 ∣ n :=
    ready 547 prime547 (by decide) (.inl (eligible_six base (k:=91) (by decide +kernel) (merge_factors (a:=49) (b:=169) (by decide +kernel) (by decide +kernel) h7 h13)))
  have h1093 : 1194649 ∣ n :=
    ready 1093 prime1093 (by decide) (.inr ⟨91,rfl,branch,base,by decide +kernel,(merge_factors (a:=49) (b:=169) (by decide +kernel) (by decide +kernel) h7 h13)⟩)
  have h6709 : 45010681 ∣ n :=
    ready 6709 prime6709 (by decide) (.inr ⟨559,rfl,branch,base,by decide +kernel,(merge_factors (a:=169) (b:=1849) (by decide +kernel) (by decide +kernel) h13 h43)⟩)
  have h46957 : 2204959849 ∣ n :=
    ready 46957 prime46957 (by decide) (.inr ⟨3913,rfl,branch,base,by decide +kernel,(merge_factors (a:=49) (b:=312481) (by decide +kernel) (by decide +kernel) h7 (merge_factors (a:=169) (b:=1849) (by decide +kernel) (by decide +kernel) h13 h43))⟩)
  have h303493 : 92108001049 ∣ n :=
    ready 303493 prime303493 (by decide) (.inr ⟨25291,rfl,branch,base,by decide +kernel,(merge_factors (a:=49) (b:=13053769) (by decide +kernel) (by decide +kernel) h7 h3613)⟩)
  have h12118003 : 146845996708009 ∣ n :=
    ready 12118003 prime12118003 (by decide) (.inl (eligible_six base (k:=2019667) (by decide +kernel) (merge_factors (a:=169) (b:=24136418881) (by decide +kernel) (by decide +kernel) h13 (merge_factors (a:=1849) (b:=13053769) (by decide +kernel) (by decide +kernel) h43 h3613))))
  have h4641961225067828949883765940427568003 : 21547804015033219335590420271323195613536806683998861370353250037189408009 ∣ n :=
    ready 4641961225067828949883765940427568003 prime4641961225067828949883765940427568003 (by decide) (.inl (eligible_six base (k:=773660204177971491647294323404594667) (by decide +kernel) (merge_factors (a:=28592263072515961) (b:=20933988681156585273524572848170921802892496078134390849) (by decide +kernel) (by decide +kernel) (merge_factors (a:=8281) (b:=3452754869281) (by decide +kernel) (by decide +kernel) (merge_factors (a:=49) (b:=169) (by decide +kernel) (by decide +kernel) h7 h13) (merge_factors (a:=1849) (b:=1867363369) (by decide +kernel) (by decide +kernel) h43 (merge_factors (a:=6241) (b:=299209) (by decide +kernel) (by decide +kernel) h79 h547))) (merge_factors (a:=701926810386153707161) (b:=29823606067476022506761658023442409) (by decide +kernel) (by decide +kernel) (merge_factors (a:=1194649) (b:=587559032306689) (by decide +kernel) (by decide +kernel) h1093 (merge_factors (a:=13053769) (b:=45010681) (by decide +kernel) (by decide +kernel) h3613 h6709)) (merge_factors (a:=2204959849) (b:=13525691218822743518701441) (by decide +kernel) (by decide +kernel) h46957 (merge_factors (a:=92108001049) (b:=146845996708009) (by decide +kernel) (by decide +kernel) h303493 h12118003))))))
  have h1303735084679157683598839450173753447 : 1699725171023370455813211904940925845936278460039969939304358560344381809 ∣ n :=
    ready 1303735084679157683598839450173753447 prime1303735084679157683598839450173753447 (by decide) (.inl (eligible_six base (k:=217289180779859613933139908362292241) (by decide +kernel) (merge_factors (a:=2694415350033775964281) (b:=17523129120902110388511247109545081277339616973801) (by decide +kernel) (by decide +kernel) (merge_factors (a:=305809) (b:=8810778459868009) (by decide +kernel) (by decide +kernel) (merge_factors (a:=49) (b:=6241) (by decide +kernel) (by decide +kernel) h7 h79) (merge_factors (a:=24649) (b:=357449732641) (by decide +kernel) (by decide +kernel) h157 (merge_factors (a:=299209) (b:=1194649) (by decide +kernel) (by decide +kernel) h547 h1093))) (merge_factors (a:=587559032306689) (b:=29823606067476022506761658023442409) (by decide +kernel) (by decide +kernel) (merge_factors (a:=13053769) (b:=45010681) (by decide +kernel) (by decide +kernel) h3613 h6709) (merge_factors (a:=2204959849) (b:=13525691218822743518701441) (by decide +kernel) (by decide +kernel) h46957 (merge_factors (a:=92108001049) (b:=146845996708009) (by decide +kernel) (by decide +kernel) h303493 h12118003))))))
  have h666777595915506994631062445239824499 : 444592362414863130009708516282058956264442292126158506477195900320601001 ∣ n :=
    ready 666777595915506994631062445239824499 prime666777595915506994631062445239824499 (by decide) (.inl (eligible_six base (k:=111129599319251165771843740873304083) (by decide +kernel) (merge_factors (a:=2355446167977721) (b:=5243077941135999547236061736399874223911509455114023409) (by decide +kernel) (by decide +kernel) (merge_factors (a:=8281) (b:=284439822241) (by decide +kernel) (by decide +kernel) (merge_factors (a:=49) (b:=169) (by decide +kernel) (by decide +kernel) h7 h13) (merge_factors (a:=1849) (b:=153834409) (by decide +kernel) (by decide +kernel) h43 (merge_factors (a:=6241) (b:=24649) (by decide +kernel) (by decide +kernel) h79 h157))) (merge_factors (a:=175802950497452109001) (b:=29823606067476022506761658023442409) (by decide +kernel) (by decide +kernel) (merge_factors (a:=299209) (b:=587559032306689) (by decide +kernel) (by decide +kernel) h547 (merge_factors (a:=13053769) (b:=45010681) (by decide +kernel) (by decide +kernel) h3613 h6709)) (merge_factors (a:=2204959849) (b:=13525691218822743518701441) (by decide +kernel) (by decide +kernel) h46957 (merge_factors (a:=92108001049) (b:=146845996708009) (by decide +kernel) (by decide +kernel) h303493 h12118003))))))
  have h9381985109786354767110386300724493 : 88021644600252879312459968285026808351734060383803900203816690107049 ∣ n :=
    ready 9381985109786354767110386300724493 prime9381985109786354767110386300724493 (by decide) (.inr ⟨781832092482196230592532191727041,rfl,branch,base,by decide +kernel,(merge_factors (a:=381163165210625161) (b:=1603673903005069667888605417191841053943309099321) (by decide +kernel) (by decide +kernel) (merge_factors (a:=8281) (b:=46028639682481) (by decide +kernel) (by decide +kernel) (merge_factors (a:=49) (b:=169) (by decide +kernel) (by decide +kernel) h7 h13) (merge_factors (a:=6241) (b:=7375202641) (by decide +kernel) (by decide +kernel) h79 (merge_factors (a:=24649) (b:=299209) (by decide +kernel) (by decide +kernel) h157 h547))) (merge_factors (a:=53771965045969) (b:=29823606067476022506761658023442409) (by decide +kernel) (by decide +kernel) (merge_factors (a:=1194649) (b:=45010681) (by decide +kernel) (by decide +kernel) h1093 h6709) (merge_factors (a:=2204959849) (b:=13525691218822743518701441) (by decide +kernel) (by decide +kernel) h46957 (merge_factors (a:=92108001049) (b:=146845996708009) (by decide +kernel) (by decide +kernel) h303493 h12118003))))⟩)
  have h8356030502489757101617244948199643 : 69823245758539222563609486651307778181276867975907865970346985327449 ∣ n :=
    ready 8356030502489757101617244948199643 prime8356030502489757101617244948199643 (by decide) (.inl (eligible_six base (k:=1392671750414959516936207491366607) (by decide +kernel) (merge_factors (a:=4170240783872461081) (b:=465089356927449848482065242429256331467024373129) (by decide +kernel) (by decide +kernel) (merge_factors (a:=90601) (b:=46028639682481) (by decide +kernel) (by decide +kernel) (merge_factors (a:=49) (b:=1849) (by decide +kernel) (by decide +kernel) h7 h43) (merge_factors (a:=6241) (b:=7375202641) (by decide +kernel) (by decide +kernel) h79 (merge_factors (a:=24649) (b:=299209) (by decide +kernel) (by decide +kernel) h157 h547))) (merge_factors (a:=15594672082081) (b:=29823606067476022506761658023442409) (by decide +kernel) (by decide +kernel) (merge_factors (a:=1194649) (b:=13053769) (by decide +kernel) (by decide +kernel) h1093 h3613) (merge_factors (a:=2204959849) (b:=13525691218822743518701441) (by decide +kernel) (by decide +kernel) h46957 (merge_factors (a:=92108001049) (b:=146845996708009) (by decide +kernel) (by decide +kernel) h303493 h12118003))))))
  have h4434378640249280619239798433503773 : 19663713925099058906708011249997760066153045033261837441229205235529 ∣ n :=
    ready 4434378640249280619239798433503773 prime4434378640249280619239798433503773 (by decide) (.inr ⟨369531553354106718269983202791981,rfl,branch,base,by decide +kernel,(merge_factors (a:=14383075356621345361) (b:=9494045295496256119593664695420456974902719001) (by decide +kernel) (by decide +kernel) (merge_factors (a:=312481) (b:=46028639682481) (by decide +kernel) (by decide +kernel) (merge_factors (a:=169) (b:=1849) (by decide +kernel) (by decide +kernel) h13 h43) (merge_factors (a:=6241) (b:=7375202641) (by decide +kernel) (by decide +kernel) h79 (merge_factors (a:=24649) (b:=299209) (by decide +kernel) (by decide +kernel) h157 h547))) (merge_factors (a:=15594672082081) (b:=608800572754931704065088095091321) (by decide +kernel) (by decide +kernel) (merge_factors (a:=1194649) (b:=13053769) (by decide +kernel) (by decide +kernel) h1093 h3613) (merge_factors (a:=45010681) (b:=13525691218822743518701441) (by decide +kernel) (by decide +kernel) h6709 (merge_factors (a:=92108001049) (b:=146845996708009) (by decide +kernel) (by decide +kernel) h303493 h12118003))))⟩)
  have h4430415919704365412830979702590197 : 19628585221569878037094889296235545110139776420249220258710920498809 ∣ n :=
    ready 4430415919704365412830979702590197 prime4430415919704365412830979702590197 (by decide) (.inr ⟨369201326642030451069248308549183,rfl,branch,base,by decide +kernel,(merge_factors (a:=7778840106339289) (b:=17523129120902110388511247109545081277339616973801) (by decide +kernel) (by decide +kernel) (merge_factors (a:=1054729) (b:=7375202641) (by decide +kernel) (by decide +kernel) (merge_factors (a:=169) (b:=6241) (by decide +kernel) (by decide +kernel) h13 h79) (merge_factors (a:=24649) (b:=299209) (by decide +kernel) (by decide +kernel) h157 h547)) (merge_factors (a:=587559032306689) (b:=29823606067476022506761658023442409) (by decide +kernel) (by decide +kernel) (merge_factors (a:=13053769) (b:=45010681) (by decide +kernel) (by decide +kernel) h3613 h6709) (merge_factors (a:=2204959849) (b:=13525691218822743518701441) (by decide +kernel) (by decide +kernel) h46957 (merge_factors (a:=92108001049) (b:=146845996708009) (by decide +kernel) (by decide +kernel) h303493 h12118003))))⟩)
  have h2411492209459338136097875027992133 : 5815294676283080354204206106191241247430881910872636818309509889689 ∣ n :=
    ready 2411492209459338136097875027992133 prime2411492209459338136097875027992133 (by decide) (.inr ⟨200957684121611511341489585666011,rfl,branch,base,by decide +kernel,(merge_factors (a:=2304610696462321) (b:=17523129120902110388511247109545081277339616973801) (by decide +kernel) (by decide +kernel) (merge_factors (a:=312481) (b:=7375202641) (by decide +kernel) (by decide +kernel) (merge_factors (a:=169) (b:=1849) (by decide +kernel) (by decide +kernel) h13 h43) (merge_factors (a:=24649) (b:=299209) (by decide +kernel) (by decide +kernel) h157 h547)) (merge_factors (a:=587559032306689) (b:=29823606067476022506761658023442409) (by decide +kernel) (by decide +kernel) (merge_factors (a:=13053769) (b:=45010681) (by decide +kernel) (by decide +kernel) h3613 h6709) (merge_factors (a:=2204959849) (b:=13525691218822743518701441) (by decide +kernel) (by decide +kernel) h46957 (merge_factors (a:=92108001049) (b:=146845996708009) (by decide +kernel) (by decide +kernel) h303493 h12118003))))⟩)
  have h388652581511151493098476509218589 : 151050829115282255410729013848151694491135684274632844299383150921 ∣ n :=
    ready 388652581511151493098476509218589 prime388652581511151493098476509218589 (by decide) (.inr ⟨32387715125929291091539709101549,rfl,branch,base,by decide +kernel,(merge_factors (a:=2255403344441569) (b:=465089356927449848482065242429256331467024373129) (by decide +kernel) (by decide +kernel) (merge_factors (a:=305809) (b:=7375202641) (by decide +kernel) (by decide +kernel) (merge_factors (a:=49) (b:=6241) (by decide +kernel) (by decide +kernel) h7 h79) (merge_factors (a:=24649) (b:=299209) (by decide +kernel) (by decide +kernel) h157 h547)) (merge_factors (a:=15594672082081) (b:=29823606067476022506761658023442409) (by decide +kernel) (by decide +kernel) (merge_factors (a:=1194649) (b:=13053769) (by decide +kernel) (by decide +kernel) h1093 h3613) (merge_factors (a:=2204959849) (b:=13525691218822743518701441) (by decide +kernel) (by decide +kernel) h46957 (merge_factors (a:=92108001049) (b:=146845996708009) (by decide +kernel) (by decide +kernel) h303493 h12118003))))⟩)
  have h369435925317577541457299485375093 : 136482902915254730675862061601205682173147814496950896594904758649 ∣ n :=
    ready 369435925317577541457299485375093 prime369435925317577541457299485375093 (by decide) (.inr ⟨30786327109798128454774957114591,rfl,branch,base,by decide +kernel,(merge_factors (a:=4170240783872461081) (b:=227276549732308644247327105492734487134820201) (by decide +kernel) (by decide +kernel) (merge_factors (a:=90601) (b:=46028639682481) (by decide +kernel) (by decide +kernel) (merge_factors (a:=49) (b:=1849) (by decide +kernel) (by decide +kernel) h7 h43) (merge_factors (a:=6241) (b:=7375202641) (by decide +kernel) (by decide +kernel) h79 (merge_factors (a:=24649) (b:=299209) (by decide +kernel) (by decide +kernel) h157 h547))) (merge_factors (a:=15594672082081) (b:=14573987098674547896936949976521) (by decide +kernel) (by decide +kernel) (merge_factors (a:=1194649) (b:=13053769) (by decide +kernel) (by decide +kernel) h1093 h3613) (merge_factors (a:=45010681) (b:=323789526727546021730641) (by decide +kernel) (by decide +kernel) h6709 (merge_factors (a:=2204959849) (b:=146845996708009) (by decide +kernel) (by decide +kernel) h46957 h12118003))))⟩)
  have h360845581145629029504245626950943 : 130209533432326744545059124681993013980753771747843573554928589249 ∣ n :=
    ready 360845581145629029504245626950943 prime360845581145629029504245626950943 (by decide) (.inl (eligible_six base (k:=60140930190938171584040937825157) (by decide +kernel) (merge_factors (a:=2255403344441569) (b:=1603673903005069667888605417191841053943309099321) (by decide +kernel) (by decide +kernel) (merge_factors (a:=305809) (b:=7375202641) (by decide +kernel) (by decide +kernel) (merge_factors (a:=49) (b:=6241) (by decide +kernel) (by decide +kernel) h7 h79) (merge_factors (a:=24649) (b:=299209) (by decide +kernel) (by decide +kernel) h157 h547)) (merge_factors (a:=53771965045969) (b:=29823606067476022506761658023442409) (by decide +kernel) (by decide +kernel) (merge_factors (a:=1194649) (b:=45010681) (by decide +kernel) (by decide +kernel) h1093 h6709) (merge_factors (a:=2204959849) (b:=13525691218822743518701441) (by decide +kernel) (by decide +kernel) h46957 (merge_factors (a:=92108001049) (b:=146845996708009) (by decide +kernel) (by decide +kernel) h303493 h12118003))))))
  have h184549569863135066324678230069147 : 34058543736668170703013705565194525279694713898237951144401307609 ∣ n :=
    ready 184549569863135066324678230069147 prime184549569863135066324678230069147 (by decide) (.inl (eligible_six base (k:=30758261643855844387446371678191) (by decide +kernel) (merge_factors (a:=2355446167977721) (b:=401652422464040810530358070255408550887602611561) (by decide +kernel) (by decide +kernel) (merge_factors (a:=8281) (b:=284439822241) (by decide +kernel) (by decide +kernel) (merge_factors (a:=49) (b:=169) (by decide +kernel) (by decide +kernel) h7 h13) (merge_factors (a:=1849) (b:=153834409) (by decide +kernel) (by decide +kernel) h43 (merge_factors (a:=6241) (b:=24649) (by decide +kernel) (by decide +kernel) h79 h157))) (merge_factors (a:=13467600851329) (b:=29823606067476022506761658023442409) (by decide +kernel) (by decide +kernel) (merge_factors (a:=299209) (b:=45010681) (by decide +kernel) (by decide +kernel) h547 h6709) (merge_factors (a:=2204959849) (b:=13525691218822743518701441) (by decide +kernel) (by decide +kernel) h46957 (merge_factors (a:=92108001049) (b:=146845996708009) (by decide +kernel) (by decide +kernel) h303493 h12118003))))))
  have h120281850455994959752320782994877 : 14467723549118334907300774463665342924080230176110810257408245129 ∣ n :=
    ready 120281850455994959752320782994877 prime120281850455994959752320782994877 (by decide) (.inr ⟨10023487537999579979360065249573,rfl,branch,base,by decide +kernel,(merge_factors (a:=2355446167977721) (b:=42654467671698952699630367282304221849840094049) (by decide +kernel) (by decide +kernel) (merge_factors (a:=8281) (b:=284439822241) (by decide +kernel) (by decide +kernel) (merge_factors (a:=49) (b:=169) (by decide +kernel) (by decide +kernel) h7 h13) (merge_factors (a:=1849) (b:=153834409) (by decide +kernel) (by decide +kernel) h43 (merge_factors (a:=6241) (b:=24649) (by decide +kernel) (by decide +kernel) h79 h157))) (merge_factors (a:=4666066239007373929) (b:=9141419235568538298075380281) (by decide +kernel) (by decide +kernel) (merge_factors (a:=299209) (b:=15594672082081) (by decide +kernel) (by decide +kernel) h547 (merge_factors (a:=1194649) (b:=13053769) (by decide +kernel) (by decide +kernel) h1093 h3613)) (merge_factors (a:=45010681) (b:=203094444084694881601) (by decide +kernel) (by decide +kernel) h6709 (merge_factors (a:=2204959849) (b:=92108001049) (by decide +kernel) (by decide +kernel) h46957 h303493))))⟩)
  have h56739825819987904059035875856149 : 3219407834082566029233133332729863079510882681494636423741110201 ∣ n :=
    ready 56739825819987904059035875856149 prime56739825819987904059035875856149 (by decide) (.inr ⟨4728318818332325338252989654679,rfl,branch,base,by decide +kernel,(merge_factors (a:=48070329958729) (b:=465089356927449848482065242429256331467024373129) (by decide +kernel) (by decide +kernel) (merge_factors (a:=312481) (b:=153834409) (by decide +kernel) (by decide +kernel) (merge_factors (a:=169) (b:=1849) (by decide +kernel) (by decide +kernel) h13 h43) (merge_factors (a:=6241) (b:=24649) (by decide +kernel) (by decide +kernel) h79 h157)) (merge_factors (a:=15594672082081) (b:=29823606067476022506761658023442409) (by decide +kernel) (by decide +kernel) (merge_factors (a:=1194649) (b:=13053769) (by decide +kernel) (by decide +kernel) h1093 h3613) (merge_factors (a:=2204959849) (b:=13525691218822743518701441) (by decide +kernel) (by decide +kernel) h46957 (merge_factors (a:=92108001049) (b:=146845996708009) (by decide +kernel) (by decide +kernel) h303493 h12118003))))⟩)
  exact (merge_factors (a:=531131821166553823402968269267845448449229343480494102346467366835483470626596) (b:=956546141401915066125820425838572763291885186189759356566798345596728958572509684477169885583674085801503997962979967122604947300495579988882933280375368890246088100252463734950678531234616108448676535479275446554540312073167959279918926440646674611697913148236823709408863489600301118157002030658692667321207803247182068710368981682417197663612168598046803730712730150308131280224655478887588745113086715865857124885798612434825628907268907920912484547083682681684107431046914414875152116341911093667009345157250717542382056767329042025741041481435453018662275114453145220631829544920546767077508730718734135254529671266122401247991942872058561260121437596835569937037922869271375419714043908835490883682401216437940738573793751834219053587530784158955777793007655126961006549529416394837171598674335885414847945918601993591163434181021474313224721199356916503037666554358934018713850885473569084288751791446608572270748780046253596367674769) (by decide +kernel) (by decide +kernel) (merge_factors (a:=44906819995691071236) (b:=11827420004745767651001035566680172944694916733591570506761) (by decide +kernel) (by decide +kernel) (merge_factors (a:=3261636) (b:=13768188723601) (by decide +kernel) (by decide +kernel) (merge_factors (a:=36) (b:=90601) (by decide +kernel) (by decide +kernel) base (merge_factors (a:=49) (b:=1849) (by decide +kernel) (by decide +kernel) h7 h43)) (merge_factors (a:=169) (b:=81468572329) (by decide +kernel) (by decide +kernel) h13 (merge_factors (a:=13053769) (b:=6241) (by decide +kernel) (by decide +kernel) h3613 h79))) (merge_factors (a:=8810778459868009) (b:=1342380818972827724200669332324256793370529) (by decide +kernel) (by decide +kernel) (merge_factors (a:=24649) (b:=357449732641) (by decide +kernel) (by decide +kernel) h157 (merge_factors (a:=299209) (b:=1194649) (by decide +kernel) (by decide +kernel) h547 h1093)) (merge_factors (a:=99246744381147169) (b:=13525691218822743518701441) (by decide +kernel) (by decide +kernel) (merge_factors (a:=45010681) (b:=2204959849) (by decide +kernel) (by decide +kernel) h6709 h46957) (merge_factors (a:=92108001049) (b:=146845996708009) (by decide +kernel) (by decide +kernel) h303493 h12118003)))) (merge_factors (a:=38626715210901428321171243537726808304511417839729893485437723588066736562486119811972254336254931055762957544224856467924594919948181906811440140010714196954279656798263622155177066986905856385133202867294148850970209614832260479950724432759414228396200341140605306788845685951695759643766232185454977460106973857446555420993112772600084827475272084256700395200921605217524460271289459006613018493472435608299277877538207965230567374197762114200557415925319268029377126829378726165211041) (b:=24763848962542736269335941964723986468939221267013721244447167434563488986164241548694846063639781737625196305240243268820710315847642748489346983326237521043226908095913631144824554181746631557264176376163614215406067479272776958440557011101349465486332348531107121925459674236595534326192084368002398176315699252088030645590805928540406207601933533000509132590701257915154620570188931495079444751825680279641160129817675831857599997422356954912551399409) (by decide +kernel) (by decide +kernel) (merge_factors (a:=16283348597625108250076619294027337647332706521036862687708121384977570643494793624264391975128114105738305611897724296040282793814618398437150964126892775119670054371547313324625825123673720366493725066796079175389281) (b:=2372160429982752598923785373589379573035845202600447874820045932390721548842134162641716897172388985546212659257199409154489583485943664668818876024310249319198563795722825002671898432169697125937553020306218381877500731178308074037043793135875464452605870667292693552961) (by decide +kernel) (by decide +kernel) (merge_factors (a:=21547804015033219335590420271323195613536806683998861370353250037189408009) (b:=755684829241287532758055091570307314668155506950290108650913214650384571879698240801061993796554963090098741819265902194145539398710812691590809) (by decide +kernel) (by decide +kernel) h4641961225067828949883765940427568003 (merge_factors (a:=1699725171023370455813211904940925845936278460039969939304358560344381809) (b:=444592362414863130009708516282058956264442292126158506477195900320601001) (by decide +kernel) (by decide +kernel) h1303735084679157683598839450173753447 h666777595915506994631062445239824499)) (merge_factors (a:=6145956922994253718035477922543318475948368160313645589855857254184753889725227281241600191260070561816571961850425096278895756128088001) (b:=385970884551377207310848180080039635193082847822331519440339502599899577098412196618829983377193590241895448262136026954622911008984961) (by decide +kernel) (by decide +kernel) (merge_factors (a:=88021644600252879312459968285026808351734060383803900203816690107049) (b:=69823245758539222563609486651307778181276867975907865970346985327449) (by decide +kernel) (by decide +kernel) h9381985109786354767110386300724493 h8356030502489757101617244948199643) (merge_factors (a:=19663713925099058906708011249997760066153045033261837441229205235529) (b:=19628585221569878037094889296235545110139776420249220258710920498809) (by decide +kernel) (by decide +kernel) h4434378640249280619239798433503773 h4430415919704365412830979702590197))) (merge_factors (a:=119887275581772101496512367198971067566383447112167856103807488223152757038425128196863108516067341874397895590552644566044673488652629882777884453537236445092661689170744973756395078297630322368281) (b:=206559443797285529823231054133740531357163899926695057277700362643065421167747446656956438888153694467874968591131187950635044435587915865571207948615730158454337765696413620136795184707038357941855275359414699487052032739775800500704816797443008347890510489) (by decide +kernel) (by decide +kernel) (merge_factors (a:=5815294676283080354204206106191241247430881910872636818309509889689) (b:=20615855645409800687834822067757841772820510343962927323425754788467691529293115176063025156650646421322102662507104114234647065729) (by decide +kernel) (by decide +kernel) h2411492209459338136097875027992133 (merge_factors (a:=151050829115282255410729013848151694491135684274632844299383150921) (b:=136482902915254730675862061601205682173147814496950896594904758649) (by decide +kernel) (by decide +kernel) h388652581511151493098476509218589 h369435925317577541457299485375093)) (merge_factors (a:=4434747089336056820822959979765315202033735984335978643033376874583737565221231809407078514177366408838115942661449673173259295641) (b:=46577502535372393679093173074999541762472378153246105595492550701001828955665082306579992185752854937308582458456419853610460929) (by decide +kernel) (by decide +kernel) (merge_factors (a:=130209533432326744545059124681993013980753771747843573554928589249) (b:=34058543736668170703013705565194525279694713898237951144401307609) (by decide +kernel) (by decide +kernel) h360845581145629029504245626950943 h184549569863135066324678230069147) (merge_factors (a:=14467723549118334907300774463665342924080230176110810257408245129) (b:=3219407834082566029233133332729863079510882681494636423741110201) (by decide +kernel) (by decide +kernel) h120281850455994959752320782994877 h56739825819987904059035875856149)))))

private theorem phi12 : divisor12.totient = 127986306630758694973460872242374043005496366906126503223165857083281885617162507661508925974620230523074710764704539217208620074984988804439505149868446152115821947186025155904797600768692862006595867551727442496401733449815875765581209136966564531261045498666829895199921971158603536476587123359563143935275679508692453905676839647550931891608169182031937152000359009277035832225448284235494227182246630514119443437090262400899001062414070709968896169169527882220632958595712123978730943176797115029863370139002656689533997159040755206451424545907907061140210390256019378217348751309754323812376037158846849471073487414948664068638593280410837939367450830722285149914506963525597044377615317636473926762249749017152226880908283812516048597924044986932369535780685892738338753592102194053415673360181980058874790485473392345194846401743037931681345944828072713511785376225374132686127811038797290224624832436815880944598392188045547996155908797738593617057747889517088208821123471906418570176129614654963366603159240704 := by
  exact (combine_totients (a:=531131821166553823402968269267845448449229343480494102346467366835483470626596) (b:=956546141401915066125820425838572763291885186189759356566798345596728958572509684477169885583674085801503997962979967122604947300495579988882933280375368890246088100252463734950678531234616108448676535479275446554540312073167959279918926440646674611697913148236823709408863489600301118157002030658692667321207803247182068710368981682417197663612168598046803730712730150308131280224655478887588745113086715865857124885798612434825628907268907920912484547083682681684107431046914414875152116341911093667009345157250717542382056767329042025741041481435453018662275114453145220631829544920546767077508730718734135254529671266122401247991942872058561260121437596835569937037922869271375419714043908835490883682401216437940738573793751834219053587530784158955777793007655126961006549529416394837171598674335885414847945918601993591163434181021474313224721199356916503037666554358934018713850885473569084288751791446608572270748780046253596367674769) (u:=133800452577417566758176269584179908823702721753951871526205634165302464872448) (v:=956546141401915066125820425838534020832219117268368308101848999792133295163094025142814428571159465469189078942480016475946753444716482545545401334462850866665890601096852453678160956043270711448698090441753653190175675731884373219212764142432478603272161356189262205894062213949517831400365413214176721974208058037112911765670831059663805334963423133369303884399811592910541409857173504754122550949898508619678509865754178748097442505783254768705026703606874784664645070319888795618071261828845721859481850154362121696701257234287910112043544279817162501290805559803784435138191460119144508711857306979652788511816031188982337375173737428064650242200861161630297583654625581091712447858089626148642695911546532194259956045859588862691425186782103659558215137713685877898368555771019079647706327458947495630242229893461091022692678429968732442352414616782221489829333412669809734962240148571434400900364414608534961226426579767561320501608448) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=44906819995691071236) (b:=11827420004745767651001035566680172944694916733591570506761) (u:=11418532122074208768) (v:=11717833005763996116486888185120317898890365536154934235136) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=3261636) (b:=13768188723601) (u:=910224) (v:=12544749558432) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=36) (b:=90601) (u:=12) (v:=75852) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=49) (b:=1849) (u:=42) (v:=1806) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime7 (by decide +kernel) (by decide +kernel)) (square_totient prime43 (by decide +kernel) (by decide +kernel)))) (combine_totients (a:=169) (b:=81468572329) (u:=156) (v:=80415061272) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime13 (by decide +kernel) (by decide +kernel)) (combine_totients (a:=13053769) (b:=6241) (u:=13050156) (v:=6162) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime3613 (by decide +kernel) (by decide +kernel)) (square_totient prime79 (by decide +kernel) (by decide +kernel))))) (combine_totients (a:=8810778459868009) (b:=1342380818972827724200669332324256793370529) (u:=8730658882187424) (v:=1342147616106168405181519228888317118760064) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=24649) (b:=357449732641) (u:=24492) (v:=356469822072) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime157 (by decide +kernel) (by decide +kernel)) (combine_totients (a:=299209) (b:=1194649) (u:=298662) (v:=1193556) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime547 (by decide +kernel) (by decide +kernel)) (square_totient prime1093 (by decide +kernel) (by decide +kernel)))) (combine_totients (a:=99246744381147169) (b:=13525691218822743518701441) (u:=99229838054007024) (v:=13525645535929309308225336) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=45010681) (b:=2204959849) (u:=45003972) (v:=2204912892) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime6709 (by decide +kernel) (by decide +kernel)) (square_totient prime46957 (by decide +kernel) (by decide +kernel))) (combine_totients (a:=92108001049) (b:=146845996708009) (u:=92107697556) (v:=146845984590006) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime303493 (by decide +kernel) (by decide +kernel)) (square_totient prime12118003 (by decide +kernel) (by decide +kernel)))))) (combine_totients (a:=38626715210901428321171243537726808304511417839729893485437723588066736562486119811972254336254931055762957544224856467924594919948181906811440140010714196954279656798263622155177066986905856385133202867294148850970209614832260479950724432759414228396200341140605306788845685951695759643766232185454977460106973857446555420993112772600084827475272084256700395200921605217524460271289459006613018493472435608299277877538207965230567374197762114200557415925319268029377126829378726165211041) (b:=24763848962542736269335941964723986468939221267013721244447167434563488986164241548694846063639781737625196305240243268820710315847642748489346983326237521043226908095913631144824554181746631557264176376163614215406067479272776958440557011101349465486332348531107121925459674236595534326192084368002398176315699252088030645590805928540406207601933533000509132590701257915154620570188931495079444751825680279641160129817675831857599997422356954912551399409) (u:=38626715210901428321171243537726782039631966849007613249050669739428547641627630047292952237625942374714849498854238936608347101508226817404061173490788645839303349038547753589837233359309201175284843986570759614479875537328338529348893522251145488042932267181848529875190111521841180203450458175634218441714540755907588752006959372807006157994029040973457036780370767722250896506119709859021996599513072788342071156943462130855667549124863175396072790332131855355027855194831315723598848) (v:=24763848962542736269335941964723000311044346098722004561265862888376542227813708667936125753748205142497984273618874230432432014452264301822386986463518420682303122982066607766418232244000013579530823574977835101534218676781141076629306823068318127223015509351776094211233256738819396177095265496856649859877127667663993247087109015337668994432248027971921595098107014241020717670774115441970353355425962582976912534963221684789446746795804242417123864576) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=16283348597625108250076619294027337647332706521036862687708121384977570643494793624264391975128114105738305611897724296040282793814618398437150964126892775119670054371547313324625825123673720366493725066796079175389281) (b:=2372160429982752598923785373589379573035845202600447874820045932390721548842134162641716897172388985546212659257199409154489583485943664668818876024310249319198563795722825002671898432169697125937553020306218381877500731178308074037043793135875464452605870667292693552961) (u:=16283348597625108250076619294027337606914119556963621222550456112130398258802125620221402977392477147807541018930954208228364034294982482840557558481400068826329545132085287944592023618432491828187432606908251078258344) (v:=2372160429982752598923785373589377965933969230024143310237566339678324314334548519332513509257213973967439925022269710358252995218159723883250272308945278122030808055480537407657652268755179546547487451459316631480882175639825106318751272270195753796701612314122694187392) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=21547804015033219335590420271323195613536806683998861370353250037189408009) (b:=755684829241287532758055091570307314668155506950290108650913214650384571879698240801061993796554963090098741819265902194145539398710812691590809) (u:=21547804015033219335590420271323195608894845458931032420469484096761840006) (v:=755684829241287532758055091570307312955186182437604839652227071746861245438553449189146103925508353835305064451900033426575773273786692224349724) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime4641961225067828949883765940427568003 (by decide +kernel) (by decide +kernel)) (combine_totients (a:=1699725171023370455813211904940925845936278460039969939304358560344381809) (b:=444592362414863130009708516282058956264442292126158506477195900320601001) (u:=1699725171023370455813211904940925844632543375360812255705519110170628362) (v:=444592362414863130009708516282058955597664696210651511846133455080776502) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime1303735084679157683598839450173753447 (by decide +kernel) (by decide +kernel)) (square_totient prime666777595915506994631062445239824499 (by decide +kernel) (by decide +kernel)))) (combine_totients (a:=6145956922994253718035477922543318475948368160313645589855857254184753889725227281241600191260070561816571961850425096278895756128088001) (b:=385970884551377207310848180080039635193082847822331519440339502599899577098412196618829983377193590241895448262136026954622911008984961) (u:=6145956922994253718035477922543317085356168977719525761044116632910028293948100612714418593116613504261190867319053385606660211998952136) (v:=385970884551377207310848180080039461034072588708886996666947573584746718994789100056422542557300557143653731436745841603607791786282672) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=88021644600252879312459968285026808351734060383803900203816690107049) (b:=69823245758539222563609486651307778181276867975907865970346985327449) (u:=88021644600252879312459968285026798969748950597449133093430389382556) (v:=69823245758539222563609486651307769825246365486150764353102037127806) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime9381985109786354767110386300724493 (by decide +kernel) (by decide +kernel)) (square_totient prime8356030502489757101617244948199643 (by decide +kernel) (by decide +kernel))) (combine_totients (a:=19663713925099058906708011249997760066153045033261837441229205235529) (b:=19628585221569878037094889296235545110139776420249220258710920498809) (u:=19663713925099058906708011249997755631774404783981218201430771731756) (v:=19628585221569878037094889296235540679723856715883807427731217908612) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime4434378640249280619239798433503773 (by decide +kernel) (by decide +kernel)) (square_totient prime4430415919704365412830979702590197 (by decide +kernel) (by decide +kernel))))) (combine_totients (a:=119887275581772101496512367198971067566383447112167856103807488223152757038425128196863108516067341874397895590552644566044673488652629882777884453537236445092661689170744973756395078297630322368281) (b:=206559443797285529823231054133740531357163899926695057277700362643065421167747446656956438888153694467874968591131187950635044435587915865571207948615730158454337765696413620136795184707038357941855275359414699487052032739775800500704816797443008347890510489) (u:=119887275581772101496512367198970384868007530589344555095302355903198480068720351268184932162264781904173395673771177052536167801400941694141554597451663858773311918398518665283084766635121715145152) (v:=206559443797285529823231054133733481900964621360733616691184026783358787503855194550801148121323816991821814743145690079575041635762157716703732133083881074186615397760275349341178314388850889175807964208570061394822944188836833969349207938599234754808250688) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=5815294676283080354204206106191241247430881910872636818309509889689) (b:=20615855645409800687834822067757841772820510343962927323425754788467691529293115176063025156650646421322102662507104114234647065729) (u:=5815294676283080354204206106191238835938672451534500720434481897556) (v:=20615855645409800687834822067757732924785136002765360875954436602682643540319107204906037291968530979092503155324024801821097532592) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime2411492209459338136097875027992133 (by decide +kernel) (by decide +kernel)) (combine_totients (a:=151050829115282255410729013848151694491135684274632844299383150921) (b:=136482902915254730675862061601205682173147814496950896594904758649) (u:=151050829115282255410729013848151305838554173123139745822873932332) (v:=136482902915254730675862061601205312737222496919409439295419383556) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime388652581511151493098476509218589 (by decide +kernel) (by decide +kernel)) (square_totient prime369435925317577541457299485375093 (by decide +kernel) (by decide +kernel)))) (combine_totients (a:=4434747089336056820822959979765315202033735984335978643033376874583737565221231809407078514177366408838115942661449673173259295641) (b:=46577502535372393679093173074999541762472378153246105595492550701001828955665082306579992185752854937308582458456419853610460929) (u:=4434747089336056820822959979765278882045341337080598227470628039519360495359659512403061473415862989347375379080955221433599725372) (v:=46577502535372393679093173074998333630026533463869154757826954231579457752065232876854937707410179571217735431799008510057021104) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=130209533432326744545059124681993013980753771747843573554928589249) (b:=34058543736668170703013705565194525279694713898237951144401307609) (u:=130209533432326744545059124681992653135172626118814069309301638306) (v:=34058543736668170703013705565194340730124850763171626466171238462) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime360845581145629029504245626950943 (by decide +kernel) (by decide +kernel)) (square_totient prime184549569863135066324678230069147 (by decide +kernel) (by decide +kernel))) (combine_totients (a:=14467723549118334907300774463665342924080230176110810257408245129) (b:=3219407834082566029233133332729863079510882681494636423741110201) (u:=14467723549118334907300774463665222642229774181151057936625250252) (v:=3219407834082566029233133332729806339685062693590577387865254052) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime120281850455994959752320782994877 (by decide +kernel) (by decide +kernel)) (square_totient prime56739825819987904059035875856149 (by decide +kernel) (by decide +kernel)))))))

def divisor18 : ℕ := 722071148305318044676647401794025765610430254815580770325628390633964214455014546783201311884231223820231417962086594541595410636046647751504614275520595561229655193201109732538545419925878853978685859856942466952338362806477858031927273139239172802318721592031959529688529515336737214598900685716469026446347341545173324452725815120222650326132798422365007909735028458713405186339641051261484160966472989408825988663518308593567601196519870791867222324904640548532915207490895741575242268350945862530937252999007875203761215807167126633271138746859879661263770116774725626638271289712082226103478713866501535648828722413141785608964519961128546651622135260945330325027735761161494730263297322569724473742624220252614368096987462887880433728792773387228270901237510590521355565436705274519045588840267992311896472102027097088821100813992575124695356786417746606068569324722682611395730036525892805293622992088658669584333600246396920713119374347245854006389072391240100242668947340532464090095089134028511192137713142274703204

private theorem tree18 {n : ℕ} (four : 4 ∣ n) (ready : ClassicalReady n) (branch : 27 ∣ n) : divisor18 ∣ n := by
  have h3 : 9 ∣ n := ready 3 prime3 (by decide) (.inl (by simpa [Eligible, Nat.prime_two.primeFactors] using four))
  have base : 36 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 4 9) four h3
  have h7 : 49 ∣ n :=
    ready 7 prime7 (by decide) (.inl (eligible_six base (k:=1) (by decide +kernel) (one_dvd n)))
  have h43 : 1849 ∣ n :=
    ready 43 prime43 (by decide) (.inl (eligible_six base (k:=7) (by decide +kernel) h7))
  have h19 : 361 ∣ n :=
    ready 19 prime19 (by decide) (.inl (eligible_eighteen base branch (k:=1) (by decide +kernel) (one_dvd n)))
  have h127 : 16129 ∣ n :=
    ready 127 prime127 (by decide) (.inl (eligible_eighteen base branch (k:=7) (by decide +kernel) h7))
  have h5419 : 29365561 ∣ n :=
    ready 5419 prime5419 (by decide) (.inl (eligible_eighteen base branch (k:=301) (by decide +kernel) (merge_factors (a:=49) (b:=1849) (by decide +kernel) (by decide +kernel) h7 h43)))
  have h2287 : 5230369 ∣ n :=
    ready 2287 prime2287 (by decide) (.inl (eligible_eighteen base branch (k:=127) (by decide +kernel) h127))
  have h4903 : 24039409 ∣ n :=
    ready 4903 prime4903 (by decide) (.inl (eligible_six base (k:=817) (by decide +kernel) (merge_factors (a:=361) (b:=1849) (by decide +kernel) (by decide +kernel) h19 h43)))
  have h14479 : 209641441 ∣ n :=
    ready 14479 prime14479 (by decide) (.inl (eligible_six base (k:=2413) (by decide +kernel) (merge_factors (a:=361) (b:=16129) (by decide +kernel) (by decide +kernel) h19 h127)))
  have h98299 : 9662693401 ∣ n :=
    ready 98299 prime98299 (by decide) (.inl (eligible_eighteen base branch (k:=5461) (by decide +kernel) (merge_factors (a:=1849) (b:=16129) (by decide +kernel) (by decide +kernel) h43 h127)))
  have h101347 : 10271214409 ∣ n :=
    ready 101347 prime101347 (by decide) (.inl (eligible_six base (k:=16891) (by decide +kernel) (merge_factors (a:=49) (b:=5822569) (by decide +kernel) (by decide +kernel) h7 (merge_factors (a:=361) (b:=16129) (by decide +kernel) (by decide +kernel) h19 h127))))
  have h304039 : 92439713521 ∣ n :=
    ready 304039 prime304039 (by decide) (.inl (eligible_eighteen base branch (k:=16891) (by decide +kernel) (merge_factors (a:=49) (b:=5822569) (by decide +kernel) (by decide +kernel) h7 (merge_factors (a:=361) (b:=16129) (by decide +kernel) (by decide +kernel) h19 h127))))
  have h617767 : 381636066289 ∣ n :=
    ready 617767 prime617767 (by decide) (.inl (eligible_six base (k:=102961) (by decide +kernel) (merge_factors (a:=361) (b:=29365561) (by decide +kernel) (by decide +kernel) h19 h5419)))
  have h71503878951240076806530665340943361223587 : 5112804705073593706227280318489644452673362960117478571456049153147327561805146569 ∣ n :=
    ready 71503878951240076806530665340943361223587 prime71503878951240076806530665340943361223587 (by decide) (.inl (eligible_eighteen base branch (k:=3972437719513337600362814741163520067977) (by decide +kernel) (merge_factors (a:=21498544666043572036684357489) (b:=734015333621017847494537299623022746892905134971361) (by decide +kernel) (by decide +kernel) (merge_factors (a:=5822569) (b:=3692278213627622452681) (by decide +kernel) (by decide +kernel) (merge_factors (a:=361) (b:=16129) (by decide +kernel) (by decide +kernel) h19 h127) (merge_factors (a:=5230369) (b:=705930731393449) (by decide +kernel) (by decide +kernel) h2287 (merge_factors (a:=24039409) (b:=29365561) (by decide +kernel) (by decide +kernel) h4903 h5419))) (merge_factors (a:=2025700968526830841) (b:=362351277422166892735963190535721) (by decide +kernel) (by decide +kernel) (merge_factors (a:=209641441) (b:=9662693401) (by decide +kernel) (by decide +kernel) h14479 h98299) (merge_factors (a:=10271214409) (b:=35278328637036525593569) (by decide +kernel) (by decide +kernel) h101347 (merge_factors (a:=92439713521) (b:=381636066289) (by decide +kernel) (by decide +kernel) h304039 h617767))))))
  have h209033027051691026084765695129550923423 : 43694806398392992305141025855074300856394386214760577136468189729752010036929 ∣ n :=
    ready 209033027051691026084765695129550923423 prime209033027051691026084765695129550923423 (by decide) (.inl (eligible_six base (k:=34838837841948504347460949188258487237) (by decide +kernel) (merge_factors (a:=1653568483630964667052729) (b:=734015333621017847494537299623022746892905134971361) (by decide +kernel) (by decide +kernel) (merge_factors (a:=667489) (b:=2477296979622083161) (by decide +kernel) (by decide +kernel) (merge_factors (a:=361) (b:=1849) (by decide +kernel) (by decide +kernel) h19 h43) (merge_factors (a:=16129) (b:=153592719922009) (by decide +kernel) (by decide +kernel) h127 (merge_factors (a:=5230369) (b:=29365561) (by decide +kernel) (by decide +kernel) h2287 h5419))) (merge_factors (a:=2025700968526830841) (b:=362351277422166892735963190535721) (by decide +kernel) (by decide +kernel) (merge_factors (a:=209641441) (b:=9662693401) (by decide +kernel) (by decide +kernel) h14479 h98299) (merge_factors (a:=10271214409) (b:=35278328637036525593569) (by decide +kernel) (by decide +kernel) h101347 (merge_factors (a:=92439713521) (b:=381636066289) (by decide +kernel) (by decide +kernel) h304039 h617767))))))
  have h70758446940448836735802329175443917167 : 5006757813424313344310185268993530417454495949979461975503931956901157305889 ∣ n :=
    ready 70758446940448836735802329175443917167 prime70758446940448836735802329175443917167 (by decide) (.inl (eligible_eighteen base branch (k:=3931024830024935374211240509746884287) (by decide +kernel) (merge_factors (a:=21052634061526492064929) (b:=734015333621017847494537299623022746892905134971361) (by decide +kernel) (by decide +kernel) (merge_factors (a:=29822521) (b:=705930731393449) (by decide +kernel) (by decide +kernel) (merge_factors (a:=1849) (b:=16129) (by decide +kernel) (by decide +kernel) h43 h127) (merge_factors (a:=24039409) (b:=29365561) (by decide +kernel) (by decide +kernel) h4903 h5419)) (merge_factors (a:=2025700968526830841) (b:=362351277422166892735963190535721) (by decide +kernel) (by decide +kernel) (merge_factors (a:=209641441) (b:=9662693401) (by decide +kernel) (by decide +kernel) h14479 h98299) (merge_factors (a:=10271214409) (b:=35278328637036525593569) (by decide +kernel) (by decide +kernel) h101347 (merge_factors (a:=92439713521) (b:=381636066289) (by decide +kernel) (by decide +kernel) h304039 h617767))))))
  have h34569179684969993621501115918682473139 : 1195028184091742107444952811624647143097447240654624671669586422789456513321 ∣ n :=
    ready 34569179684969993621501115918682473139 prime34569179684969993621501115918682473139 (by decide) (.inl (eligible_eighteen base branch (k:=1920509982498332978972284217704581841) (by decide +kernel) (merge_factors (a:=35872929130696159007401) (b:=102817324435312150342877733982257598955691046829881) (by decide +kernel) (by decide +kernel) (merge_factors (a:=17689) (b:=2027979486160673809) (by decide +kernel) (by decide +kernel) (merge_factors (a:=49) (b:=361) (by decide +kernel) (by decide +kernel) h7 h19) (merge_factors (a:=16129) (b:=125734979611921) (by decide +kernel) (by decide +kernel) h127 (merge_factors (a:=5230369) (b:=24039409) (by decide +kernel) (by decide +kernel) h2287 h4903))) (merge_factors (a:=283750412491362961) (b:=362351277422166892735963190535721) (by decide +kernel) (by decide +kernel) (merge_factors (a:=29365561) (b:=9662693401) (by decide +kernel) (by decide +kernel) h5419 h98299) (merge_factors (a:=10271214409) (b:=35278328637036525593569) (by decide +kernel) (by decide +kernel) h101347 (merge_factors (a:=92439713521) (b:=381636066289) (by decide +kernel) (by decide +kernel) h304039 h617767))))))
  have h3841246187888128489959068718127623103 : 14755172275965079321031453213834395672419234959348724909579071564419348609 ∣ n :=
    ready 3841246187888128489959068718127623103 prime3841246187888128489959068718127623103 (by decide) (.inl (eligible_six base (k:=640207697981354748326511453021270517) (by decide +kernel) (merge_factors (a:=183736969425643207769209) (b:=2230720893219340850602813433804319822925028997121) (by decide +kernel) (by decide +kernel) (merge_factors (a:=90601) (b:=2027979486160673809) (by decide +kernel) (by decide +kernel) (merge_factors (a:=49) (b:=1849) (by decide +kernel) (by decide +kernel) h7 h43) (merge_factors (a:=16129) (b:=125734979611921) (by decide +kernel) (by decide +kernel) h127 (merge_factors (a:=5230369) (b:=24039409) (by decide +kernel) (by decide +kernel) h2287 h4903))) (merge_factors (a:=6156238523813401) (b:=362351277422166892735963190535721) (by decide +kernel) (by decide +kernel) (merge_factors (a:=29365561) (b:=209641441) (by decide +kernel) (by decide +kernel) h5419 h14479) (merge_factors (a:=10271214409) (b:=35278328637036525593569) (by decide +kernel) (by decide +kernel) h101347 (merge_factors (a:=92439713521) (b:=381636066289) (by decide +kernel) (by decide +kernel) h304039 h617767))))))
  have h557395016235180539513922446377617163 : 310689204123817177225812754608881758375208700750736502263676117792168569 ∣ n :=
    ready 557395016235180539513922446377617163 prime557395016235180539513922446377617163 (by decide) (.inl (eligible_eighteen base branch (k:=30966389790843363306329024798756509) (by decide +kernel) (merge_factors (a:=4112409074502895282081) (b:=233176534558240958383827878402011339334461785001) (by decide +kernel) (by decide +kernel) (merge_factors (a:=17689) (b:=232483977302441929) (by decide +kernel) (by decide +kernel) (merge_factors (a:=49) (b:=361) (by decide +kernel) (by decide +kernel) h7 h19) (merge_factors (a:=1849) (b:=125734979611921) (by decide +kernel) (by decide +kernel) h43 (merge_factors (a:=5230369) (b:=24039409) (by decide +kernel) (by decide +kernel) h2287 h4903))) (merge_factors (a:=6156238523813401) (b:=37876462007811032683441134531601) (by decide +kernel) (by decide +kernel) (merge_factors (a:=29365561) (b:=209641441) (by decide +kernel) (by decide +kernel) h5419 h14479) (merge_factors (a:=9662693401) (b:=3919865863061655958201) (by decide +kernel) (by decide +kernel) h98299 (merge_factors (a:=10271214409) (b:=381636066289) (by decide +kernel) (by decide +kernel) h101347 h617767))))))
  have h270018673069170913931234520374027767 : 72910083806035805784602932220455136470961318197728078277730450487006289 ∣ n :=
    ready 270018673069170913931234520374027767 prime270018673069170913931234520374027767 (by decide) (.inl (eligible_six base (k:=45003112178195152321872420062337961) (by decide +kernel) (merge_factors (a:=2759179560639664561) (b:=734015333621017847494537299623022746892905134971361) (by decide +kernel) (by decide +kernel) (merge_factors (a:=17689) (b:=155982789340249) (by decide +kernel) (by decide +kernel) (merge_factors (a:=49) (b:=361) (by decide +kernel) (by decide +kernel) h7 h19) (merge_factors (a:=1849) (b:=84360621601) (by decide +kernel) (by decide +kernel) h43 (merge_factors (a:=16129) (b:=5230369) (by decide +kernel) (by decide +kernel) h127 h2287))) (merge_factors (a:=2025700968526830841) (b:=362351277422166892735963190535721) (by decide +kernel) (by decide +kernel) (merge_factors (a:=209641441) (b:=9662693401) (by decide +kernel) (by decide +kernel) h14479 h98299) (merge_factors (a:=10271214409) (b:=35278328637036525593569) (by decide +kernel) (by decide +kernel) h101347 (merge_factors (a:=92439713521) (b:=381636066289) (by decide +kernel) (by decide +kernel) h304039 h617767))))))
  have h261950813418014380202859535754160127 : 68618228650359382654396342687590432971544649063645890926279387156656129 ∣ n :=
    ready 261950813418014380202859535754160127 prime261950813418014380202859535754160127 (by decide) (.inl (eligible_eighteen base branch (k:=14552822967667465566825529764120007) (by decide +kernel) (merge_factors (a:=3749734069911085872841) (b:=56479913609791416960732984647219686294598469289) (by decide +kernel) (by decide +kernel) (merge_factors (a:=29822521) (b:=125734979611921) (by decide +kernel) (by decide +kernel) (merge_factors (a:=1849) (b:=16129) (by decide +kernel) (by decide +kernel) h43 h127) (merge_factors (a:=5230369) (b:=24039409) (by decide +kernel) (by decide +kernel) h2287 h4903)) (merge_factors (a:=6156238523813401) (b:=9174419313240916659155168636689) (by decide +kernel) (by decide +kernel) (merge_factors (a:=29365561) (b:=209641441) (by decide +kernel) (by decide +kernel) h5419 h14479) (merge_factors (a:=9662693401) (b:=949468117480727324089) (by decide +kernel) (by decide +kernel) h98299 (merge_factors (a:=10271214409) (b:=92439713521) (by decide +kernel) (by decide +kernel) h101347 h304039))))))
  have h82096375219206345679665135708014443 : 6739814824132717762646259697254934342798613211475359468374061496600249 ∣ n :=
    ready 82096375219206345679665135708014443 prime82096375219206345679665135708014443 (by decide) (.inl (eligible_six base (k:=13682729203201057613277522618002407) (by decide +kernel) (merge_factors (a:=83926715806181536369) (b:=2230720893219340850602813433804319822925028997121) (by decide +kernel) (by decide +kernel) (merge_factors (a:=667489) (b:=125734979611921) (by decide +kernel) (by decide +kernel) (merge_factors (a:=361) (b:=1849) (by decide +kernel) (by decide +kernel) h19 h43) (merge_factors (a:=5230369) (b:=24039409) (by decide +kernel) (by decide +kernel) h2287 h4903)) (merge_factors (a:=6156238523813401) (b:=362351277422166892735963190535721) (by decide +kernel) (by decide +kernel) (merge_factors (a:=29365561) (b:=209641441) (by decide +kernel) (by decide +kernel) h5419 h14479) (merge_factors (a:=10271214409) (b:=35278328637036525593569) (by decide +kernel) (by decide +kernel) h101347 (merge_factors (a:=92439713521) (b:=381636066289) (by decide +kernel) (by decide +kernel) h304039 h617767))))))
  have h78379110417272215440461953312051279 : 6143284949802949922019433557511558002262559079293610666351774725535841 ∣ n :=
    ready 78379110417272215440461953312051279 prime78379110417272215440461953312051279 (by decide) (.inl (eligible_six base (k:=13063185069545369240076992218675213) (by decide +kernel) (merge_factors (a:=48738276011095218814379689) (b:=3501289297191092325560466356568416961477121) (by decide +kernel) (by decide +kernel) (merge_factors (a:=9670952281) (b:=5039656343548369) (by decide +kernel) (by decide +kernel) (merge_factors (a:=1849) (b:=5230369) (by decide +kernel) (by decide +kernel) h43 h2287) (merge_factors (a:=24039409) (b:=209641441) (by decide +kernel) (by decide +kernel) h4903 h14479)) (merge_factors (a:=99247595690100415009) (b:=35278328637036525593569) (by decide +kernel) (by decide +kernel) (merge_factors (a:=9662693401) (b:=10271214409) (by decide +kernel) (by decide +kernel) h98299 h101347) (merge_factors (a:=92439713521) (b:=381636066289) (by decide +kernel) (by decide +kernel) h304039 h617767)))))
  have h44637471330223523736590837979281983 : 1992503846756527037667345967342568830617443468393058992972744228412289 ∣ n :=
    ready 44637471330223523736590837979281983 prime44637471330223523736590837979281983 (by decide) (.inl (eligible_eighteen base branch (k:=2479859518345751318699490998848999) (by decide +kernel) (merge_factors (a:=8378167252164241) (b:=734015333621017847494537299623022746892905134971361) (by decide +kernel) (by decide +kernel) (merge_factors (a:=17689) (b:=473637133369) (by decide +kernel) (by decide +kernel) (merge_factors (a:=49) (b:=361) (by decide +kernel) (by decide +kernel) h7 h19) (merge_factors (a:=16129) (b:=29365561) (by decide +kernel) (by decide +kernel) h127 h5419)) (merge_factors (a:=2025700968526830841) (b:=362351277422166892735963190535721) (by decide +kernel) (by decide +kernel) (merge_factors (a:=209641441) (b:=9662693401) (by decide +kernel) (by decide +kernel) h14479 h98299) (merge_factors (a:=10271214409) (b:=35278328637036525593569) (by decide +kernel) (by decide +kernel) h101347 (merge_factors (a:=92439713521) (b:=381636066289) (by decide +kernel) (by decide +kernel) h304039 h617767))))))
  have h14667180345286093576766435952749923 : 215126179281146691197040685658417051233308679079256978201425776505929 ∣ n :=
    ready 14667180345286093576766435952749923 prime14667180345286093576766435952749923 (by decide) (.inl (eligible_eighteen base branch (k:=814843352515894087598135330708329) (by decide +kernel) (merge_factors (a:=2759179560639664561) (b:=240640260826451103710177459717041056722607254881) (by decide +kernel) (by decide +kernel) (merge_factors (a:=17689) (b:=155982789340249) (by decide +kernel) (by decide +kernel) (merge_factors (a:=49) (b:=361) (by decide +kernel) (by decide +kernel) h7 h19) (merge_factors (a:=1849) (b:=84360621601) (by decide +kernel) (by decide +kernel) h43 (merge_factors (a:=16129) (b:=5230369) (by decide +kernel) (by decide +kernel) h127 h2287))) (merge_factors (a:=705930731393449) (b:=340883673319402160048946784338169) (by decide +kernel) (by decide +kernel) (merge_factors (a:=24039409) (b:=29365561) (by decide +kernel) (by decide +kernel) h4903 h5419) (merge_factors (a:=9662693401) (b:=35278328637036525593569) (by decide +kernel) (by decide +kernel) h98299 (merge_factors (a:=92439713521) (b:=381636066289) (by decide +kernel) (by decide +kernel) h304039 h617767))))))
  have h5077898000961363149246511915945679 : 25785048108167408026589347834642634150103890677469551508424878771041 ∣ n :=
    ready 5077898000961363149246511915945679 prime5077898000961363149246511915945679 (by decide) (.inl (eligible_six base (k:=846316333493560524874418652657613) (by decide +kernel) (merge_factors (a:=12681523227645544321) (b:=56479913609791416960732984647219686294598469289) (by decide +kernel) (by decide +kernel) (merge_factors (a:=17689) (b:=716915779730089) (by decide +kernel) (by decide +kernel) (merge_factors (a:=49) (b:=361) (by decide +kernel) (by decide +kernel) h7 h19) (merge_factors (a:=1849) (b:=387731627761) (by decide +kernel) (by decide +kernel) h43 (merge_factors (a:=16129) (b:=24039409) (by decide +kernel) (by decide +kernel) h127 h4903))) (merge_factors (a:=6156238523813401) (b:=9174419313240916659155168636689) (by decide +kernel) (by decide +kernel) (merge_factors (a:=29365561) (b:=209641441) (by decide +kernel) (by decide +kernel) h5419 h14479) (merge_factors (a:=9662693401) (b:=949468117480727324089) (by decide +kernel) (by decide +kernel) h98299 (merge_factors (a:=10271214409) (b:=92439713521) (by decide +kernel) (by decide +kernel) h101347 h304039))))))
  exact (merge_factors (a:=51469468787152518153099758237275586339627377878192217049788001372742212756463071997444) (b:=14029116004507061434304321475169760788471536775697380821233833580108566312349572019859291160803378824326568037107189315599003648112630100314861961587288352607209947681159878947507592945690466822603558497047579452931788684552578846053223985956751978347734242989489355929595075000567769143994770313044618423338207218720325732675754379119103771131371902301327008525898088468249971793871214433125109508182864174402319332870662937857155316668824396401682266520049477744600573267484024374090422153544976062331885107584984995815549371450494085841843397311153538439030907352478372505363639274605437636591995092134745658433665731742316302168528598465063466322231098794026311123409393340254638943082009891763806930497619458519849966737221616161722025352451675445114443289694391465975431516146729256148690619061370060900502419267207173274923627385972257581020277826449278782312313188716530180262318366028701724316393401763509020877688751597388477182041) (by decide +kernel) (by decide +kernel) (merge_factors (a:=557684324973060537924) (b:=92291403007676069978057712239522231919721444696069644033229194481) (by decide +kernel) (by decide +kernel) (merge_factors (a:=3261636) (b:=170983005146209) (by decide +kernel) (by decide +kernel) (merge_factors (a:=36) (b:=90601) (by decide +kernel) (by decide +kernel) base (merge_factors (a:=49) (b:=1849) (by decide +kernel) (by decide +kernel) h7 h43)) (merge_factors (a:=361) (b:=473637133369) (by decide +kernel) (by decide +kernel) h19 (merge_factors (a:=16129) (b:=29365561) (by decide +kernel) (by decide +kernel) h127 h5419))) (merge_factors (a:=26359262309948739218161) (b:=3501289297191092325560466356568416961477121) (by decide +kernel) (by decide +kernel) (merge_factors (a:=5230369) (b:=5039656343548369) (by decide +kernel) (by decide +kernel) h2287 (merge_factors (a:=24039409) (b:=209641441) (by decide +kernel) (by decide +kernel) h4903 h14479)) (merge_factors (a:=99247595690100415009) (b:=35278328637036525593569) (by decide +kernel) (by decide +kernel) (merge_factors (a:=9662693401) (b:=10271214409) (by decide +kernel) (by decide +kernel) h98299 h101347) (merge_factors (a:=92439713521) (b:=381636066289) (by decide +kernel) (by decide +kernel) h304039 h617767)))) (merge_factors (a:=6127653552092020217639651722794483542152743201756011654768489209132301349631079285247548841299469772349368431370399428121835863288849832995070692751979739783588806898568455893621622117541784568205943089448601811070444671924801403676817621008908371800306456934909701734471658849838356729748873518522007086808484552580977596640129393333724758277090548955725887289310989199798359915081097688714078482478930784573586814172576004989879925058288742994516512649) (b:=2289476042541183038245781243483313150082053292614285413958394725957436164287494751053983178254225339663701501910215481902521949586362607850835866568263542720779048287336862159446299702156092792815839365127959291056878182829809409829863123801216069107761157560211761062765883125193351228819902647137095031774193708086239500644326033621503199686040165590788164021123655723986252017404093747943760775603810500657702203105391537611053572758651000263554635932523283999499881971853998024201809) (by decide +kernel) (by decide +kernel) (merge_factors (a:=1118524774576692540900155641256556615089737079852940492431408928206159354076524271934393729654370698352808350751930978601492913103991375605936516628362842346922112224681226257977375605681568394271224684304892968050856711393587028133289) (b:=5478335117262861107592043591599474594839717034679024541286852356275120949878177714003344756366412095676092939542630688280620468381635523778181511296764038049344044663042458897082207947958939336031430517068547247231510241) (by decide +kernel) (by decide +kernel) (merge_factors (a:=5112804705073593706227280318489644452673362960117478571456049153147327561805146569) (b:=218769313341216794300101923334194682909503097355592783639573527186053136121141958657372311570763872706603270010988886951370787237028483556085425039174881) (by decide +kernel) (by decide +kernel) h71503878951240076806530665340943361223587 (merge_factors (a:=43694806398392992305141025855074300856394386214760577136468189729752010036929) (b:=5006757813424313344310185268993530417454495949979461975503931956901157305889) (by decide +kernel) (by decide +kernel) h209033027051691026084765695129550923423 h70758446940448836735802329175443917167)) (merge_factors (a:=1195028184091742107444952811624647143097447240654624671669586422789456513321) (b:=4584272731129402606738689826444919254258839314924312608784351729074394637630895130164518726652929434925045905990586014006342432425137956503670521) (by decide +kernel) (by decide +kernel) h34569179684969993621501115918682473139 (merge_factors (a:=14755172275965079321031453213834395672419234959348724909579071564419348609) (b:=310689204123817177225812754608881758375208700750736502263676117792168569) (by decide +kernel) (by decide +kernel) h3841246187888128489959068718127623103 h557395016235180539513922446377617163))) (merge_factors (a:=33719029374635556392686099877925389528687277794371150783515198753859014350378955050812393109096438172492997331793316397115888984377800348569628463242502225359317825371845715408320041495304666435070158082860024969) (b:=67898634243113596784576147580281301263443661541856677165262080342709065412817598999443755497594234941226451737875415179735270786496397976948109592955069587814210564416392899676982444854645718976601340163914966668395494206409103728336267559328474456005347513885008477927252361) (by decide +kernel) (by decide +kernel) (merge_factors (a:=72910083806035805784602932220455136470961318197728078277730450487006289) (b:=462474154663420537924814112652550219644998640745561842138593814000043816364686826489361385664918635338552711131615584796769625832704668776121) (by decide +kernel) (by decide +kernel) h270018673069170913931234520374027767 (merge_factors (a:=68618228650359382654396342687590432971544649063645890926279387156656129) (b:=6739814824132717762646259697254934342798613211475359468374061496600249) (by decide +kernel) (by decide +kernel) h261950813418014380202859535754160127 h82096375219206345679665135708014443)) (merge_factors (a:=12240518894203855826389937325935278651209183668297873424380116765514356904016508786350773724556254571568987029582588453173052389692194350049) (b:=5547038882090614139061877201459604388286806845636623600856242229119743481229101341717390451839684509727198031766008043366750244570002089) (by decide +kernel) (by decide +kernel) (merge_factors (a:=6143284949802949922019433557511558002262559079293610666351774725535841) (b:=1992503846756527037667345967342568830617443468393058992972744228412289) (by decide +kernel) (by decide +kernel) h78379110417272215440461953312051279 h44637471330223523736590837979281983) (merge_factors (a:=215126179281146691197040685658417051233308679079256978201425776505929) (b:=25785048108167408026589347834642634150103890677469551508424878771041) (by decide +kernel) (by decide +kernel) h14667180345286093576766435952749923 h5077898000961363149246511915945679)))))

private theorem phi18 : divisor18.totient = 189225214091595612693375736193732073753922387959984198848072013115163116067364004822914205311044378116398458457850209054626714944905912540951300754460278165256404955391296196880932505245380237250972248822586068924706674912600312666884073102024706189260542358669807571437331001213753012850639778931028209162736350856283230743128913925957977939077955077150777164805305778730364016986747761849657204738505970659351697195961951652870140514827664349884042682163339752798915900877760646063966791369661152022094253254554146704475113580630402995924599489661235775290361246880022099529569765557809360446690936568343162088472726771181469168391424816909204951548603146855753357181576537070286420700275959796356207948694850497256277254940939103200761719571578138959820579822948134853640083884330084365701248586637219877556751504276690842337576785973145029970535182433407079325734005028899486946749326264805807076252356708596488486537748937646463594925109672422496784815957276579326258172805579964755887167151443345927636858220731856584704 := by
  exact (combine_totients (a:=51469468787152518153099758237275586339627377878192217049788001372742212756463071997444) (b:=14029116004507061434304321475169760788471536775697380821233833580108566312349572019859291160803378824326568037107189315599003648112630100314861961587288352607209947681159878947507592945690466822603558497047579452931788684552578846053223985956751978347734242989489355929595075000567769143994770313044618423338207218720325732675754379119103771131371902301327008525898088468249971793871214433125109508182864174402319332870662937857155316668824396401682266520049477744600573267484024374090422153544976062331885107584984995815549371450494085841843397311153538439030907352478372505363639274605437636591995092134745658433665731742316302168528598465063466322231098794026311123409393340254638943082009891763806930497619458519849966737221616161722025352451675445114443289694391465975431516146729256148690619061370060900502419267207173274923627385972257581020277826449278782312313188716530180262318366028701724316393401763509020877688751597388477182041) (u:=13488035456460992143983349594440273903248063426026480191183829134825292821944736104448) (v:=14029116004507061434304321475169756270022556235507738614989334645142244864112740404749598299597298093394421181843948721073697057079220986657071856127148685663523601160698310979241770275927561000147904613222598215635887766183139138978530288357728989146490887034429332421607448874296080872234202178785131581331677876184215177547066348036595254802106573842998276943689065093210372087678168723590202290741794372156919660322860213470578220751830151281724651737091713802085470898530931119024963533332626237462329844031714722118097252640150308934826894031311997219046784896901093333903536826536469306270190000011263640951948057014327160082269758909962374322380933887669146584837159404714786375854736934355054804443999224259097991682381795031013115708624389084621456393442844575974120755761308419098473696161900556688910172115282194328285049042317719558129065086500768042030914252469843898075652440041336810903245929717062745154464856172945030504448) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=557684324973060537924) (b:=92291403007676069978057712239522231919721444696069644033229194481) (u:=146253681265203372672) (v:=92223562099630110748021518449030287718601493491126720059789587584) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=3261636) (b:=170983005146209) (u:=910224) (v:=160678779361128) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=36) (b:=90601) (u:=12) (v:=75852) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=49) (b:=1849) (u:=42) (v:=1806) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime7 (by decide +kernel) (by decide +kernel)) (square_totient prime43 (by decide +kernel) (by decide +kernel)))) (combine_totients (a:=361) (b:=473637133369) (u:=342) (v:=469820992284) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime19 (by decide +kernel) (by decide +kernel)) (combine_totients (a:=16129) (b:=29365561) (u:=16002) (v:=29360142) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime127 (by decide +kernel) (by decide +kernel)) (square_totient prime5419 (by decide +kernel) (by decide +kernel))))) (combine_totients (a:=26359262309948739218161) (b:=3501289297191092325560466356568416961477121) (u:=26340543467269663979304) (v:=3501201948024558680164695000270345859023696) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=5230369) (b:=5039656343548369) (u:=5228082) (v:=5038280475950772) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime2287 (by decide +kernel) (by decide +kernel)) (combine_totients (a:=24039409) (b:=209641441) (u:=24034506) (v:=209626962) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime4903 (by decide +kernel) (by decide +kernel)) (square_totient prime14479 (by decide +kernel) (by decide +kernel)))) (combine_totients (a:=99247595690100415009) (b:=35278328637036525593569) (u:=99245606764969422324) (v:=35278155498771889685604) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=9662693401) (b:=10271214409) (u:=9662595102) (v:=10271113062) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime98299 (by decide +kernel) (by decide +kernel)) (square_totient prime101347 (by decide +kernel) (by decide +kernel))) (combine_totients (a:=92439713521) (b:=381636066289) (u:=92439409482) (v:=381635448522) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime304039 (by decide +kernel) (by decide +kernel)) (square_totient prime617767 (by decide +kernel) (by decide +kernel)))))) (combine_totients (a:=6127653552092020217639651722794483542152743201756011654768489209132301349631079285247548841299469772349368431370399428121835863288849832995070692751979739783588806898568455893621622117541784568205943089448601811070444671924801403676817621008908371800306456934909701734471658849838356729748873518522007086808484552580977596640129393333724758277090548955725887289310989199798359915081097688714078482478930784573586814172576004989879925058288742994516512649) (b:=2289476042541183038245781243483313150082053292614285413958394725957436164287494751053983178254225339663701501910215481902521949586362607850835866568263542720779048287336862159446299702156092792815839365127959291056878182829809409829863123801216069107761157560211761062765883125193351228819902647137095031774193708086239500644326033621503199686040165590788164021123655723986252017404093747943760775603810500657702203105391537611053572758651000263554635932523283999499881971853998024201809) (u:=6127653552092020217639651722794483529270883489726740486220109841997055108145826549835935567137302620092244428265959900447299133011536528645900392086017668291673483863717701443248776379344470154588814925817523150057218554842574243095095680602192984839963658742656114552431772200327459500728786557750220166398177884534865172709114892175256942810976412567860849814887575178323227797591089237652990208683732241501628785762670155402562045560276034872068928448) (v:=2289476042541183038245781243483312417508608468279576541997834186216068852830846112256078313211027483205444997291246641670719938557852146306687804950227285807413718928030549156578991739925221141301030582287660454283838307150165868311128504014030191353807670359741759695154675190366760426969837333712618835804904811644741298895028219293923244917425081843177385424457523522228586657053093292129687564920699325664706708250408721856842038994866327257615127846276610438988443342016963892021376) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=1118524774576692540900155641256556615089737079852940492431408928206159354076524271934393729654370698352808350751930978601492913103991375605936516628362842346922112224681226257977375605681568394271224684304892968050856711393587028133289) (b:=5478335117262861107592043591599474594839717034679024541286852356275120949878177714003344756366412095676092939542630688280620468381635523778181511296764038049344044663042458897082207947958939336031430517068547247231510241) (u:=1118524774576692540900155641256556615068562839245094904729831084106488666579651544223983563711537199765302574168825718482376465942979196286830924677023925461889031831296562397512832159738964774216706476773206520859440130465268530408024) (v:=5478335117262861107592043591599474583426594664674124823054780803335286816603238879982712158819147788626209290921540300280425584279350444744036366765574826721540307125366477317643113038903357929101103710184342369383221352) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=5112804705073593706227280318489644452673362960117478571456049153147327561805146569) (b:=218769313341216794300101923334194682909503097355592783639573527186053136121141958657372311570763872706603270010988886951370787237028483556085425039174881) (u:=5112804705073593706227280318489644452673291456238527331379242622481986618443922982) (v:=218769313341216794300101923334194682905364742974024118855515536290746135212987559615422284987753743979877252583262569819908264253411440699413331298279332) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime71503878951240076806530665340943361223587 (by decide +kernel) (by decide +kernel)) (combine_totients (a:=43694806398392992305141025855074300856394386214760577136468189729752010036929) (b:=5006757813424313344310185268993530417454495949979461975503931956901157305889) (u:=43694806398392992305141025855074300856185353187708886110383424034622459113506) (v:=5006757813424313344310185268993530417383737503039013138768129627725713388722) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime209033027051691026084765695129550923423 (by decide +kernel) (by decide +kernel)) (square_totient prime70758446940448836735802329175443917167 (by decide +kernel) (by decide +kernel)))) (combine_totients (a:=1195028184091742107444952811624647143097447240654624671669586422789456513321) (b:=4584272731129402606738689826444919254258839314924312608784351729074394637630895130164518726652929434925045905990586014006342432425137956503670521) (u:=1195028184091742107444952811624647143062878060969654678048085306870774040182) (v:=4584272731129402606738689826444919244840946103651262087105590298886561372168430274140309421780334431450939521962049258275474872702069220678361436) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime34569179684969993621501115918682473139 (by decide +kernel) (by decide +kernel)) (combine_totients (a:=14755172275965079321031453213834395672419234959348724909579071564419348609) (b:=310689204123817177225812754608881758375208700750736502263676117792168569) (u:=14755172275965079321031453213834395668577988771460596419620002846291725506) (v:=310689204123817177225812754608881757817813684515555962749753671414551406) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime3841246187888128489959068718127623103 (by decide +kernel) (by decide +kernel)) (square_totient prime557395016235180539513922446377617163 (by decide +kernel) (by decide +kernel))))) (combine_totients (a:=33719029374635556392686099877925389528687277794371150783515198753859014350378955050812393109096438172492997331793316397115888984377800348569628463242502225359317825371845715408320041495304666435070158082860024969) (b:=67898634243113596784576147580281301263443661541856677165262080342709065412817598999443755497594234941226451737875415179735270786496397976948109592955069587814210564416392899676982444854645718976601340163914966668395494206409103728336267559328474456005347513885008477927252361) (u:=33719029374635556392686099877925388864362921883895318022836663024404300869720155842378933266179503863683221490949673304161618321697750042144840387026926710720533484590667162601102625898704087204311980621059189464) (v:=67898634243113596784576147580281280875350020842046339484817287307510740358499532966685363597937516154196758594814054708729407609544179663963663084647558280199082873554727172539987303362063105325018175140794837616483792104454142708452459262220458864756789697646698457380315184) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=72910083806035805784602932220455136470961318197728078277730450487006289) (b:=462474154663420537924814112652550219644998640745561842138593814000043816364686826489361385664918635338552711131615584796769625832704668776121) (u:=72910083806035805784602932220455136200942645128557164346495930112978522) (v:=462474154663420537924814112652550212246190819120005975301183851609219963097840718583999346368014642715423624754146227134076648855390148947612) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime270018673069170913931234520374027767 (by decide +kernel) (by decide +kernel)) (combine_totients (a:=68618228650359382654396342687590432971544649063645890926279387156656129) (b:=6739814824132717762646259697254934342798613211475359468374061496600249) (u:=68618228650359382654396342687590432709593835645631510723419851402496002) (v:=6739814824132717762646259697254934260702237992269013788708925788585806) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime261950813418014380202859535754160127 (by decide +kernel) (by decide +kernel)) (square_totient prime82096375219206345679665135708014443 (by decide +kernel) (by decide +kernel)))) (combine_totients (a:=12240518894203855826389937325935278651209183668297873424380116765514356904016508786350773724556254571568987029582588453173052389692194350049) (b:=5547038882090614139061877201459604388286806845636623600856242229119743481229101341717390451839684509727198031766008043366750244570002089) (u:=12240518894203855826389937325935278220817798836305566810847909721569114856546175559591216767284395439232443424082392380326438161933457335972) (v:=5547038882090614139061877201459602917704060305076643848146076171725782661549555073623088336495456819906867571887749065391567664676624172) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=6143284949802949922019433557511558002262559079293610666351774725535841) (b:=1992503846756527037667345967342568830617443468393058992972744228412289) (u:=6143284949802949922019433557511557923883448662021395225889821413484562) (v:=1992503846756527037667345967342568785979972138169535256381906249130306) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime78379110417272215440461953312051279 (by decide +kernel) (by decide +kernel)) (square_totient prime44637471330223523736590837979281983 (by decide +kernel) (by decide +kernel))) (combine_totients (a:=215126179281146691197040685658417051233308679079256978201425776505929) (b:=25785048108167408026589347834642634150103890677469551508424878771041) (u:=215126179281146691197040685658417036566128333793163401434989823756006) (v:=25785048108167408026589347834642629072205889716106402261912962825362) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime14667180345286093576766435952749923 (by decide +kernel) (by decide +kernel)) (square_totient prime5077898000961363149246511915945679 (by decide +kernel) (by decide +kernel)))))))

def divisorFive : ℕ := 278570844381459466387279161770375262662335680477485917248543565267351986600427880081835648552092329649265641023811248911579100418479462068190848605971816700182953002632889970173828980395769980521401134854405761306215572718886254823636167772416087320008049883772264290594034924373806830605756460246225364744685872894607207567236386600672281416372603325590464785975316318940065383441203937554660781623343571780144549718036747241828958374316331477984481167387851230540293870973632049379582230574544461017239440150908278283721091051297385528798042298737765820795666181178692786412942317150095771083349632269327021057905714679397948660520609213114515992909121862793787694339713183040411014530249564870306942524219828505711953491676267357954476876958084162266131768053207592499945237334130321680579067346613078714426510558505218874481660159591582804071775181250117053053233652342710520546498933032895357277942061171771030258637455471754661694976554077501736973545385313817438014156444848333029547060127073508728703431588405550458040155496741962281800

private theorem treeFive {n : ℕ} (base : 8 ∣ n) (ready : FiveReady n) : divisorFive ∣ n := by
  have four : 4 ∣ n := dvd_trans (by decide : 4 ∣ 8) base
  have h5 : 25 ∣ n :=
    ready 5 prime5 (by decide) (eligible_fourfold base (k:=1) (by decide +kernel) (one_dvd n))
  have h11 : 121 ∣ n :=
    ready 11 prime11 (by decide) (eligible_double four (k:=5) (by decide +kernel) h5)
  have h23 : 529 ∣ n :=
    ready 23 prime23 (by decide) (eligible_double four (k:=11) (by decide +kernel) h11)
  have h47 : 2209 ∣ n :=
    ready 47 prime47 (by decide) (eligible_double four (k:=23) (by decide +kernel) h23)
  have h461 : 212521 ∣ n :=
    ready 461 prime461 (by decide) (eligible_fourfold base (k:=115) (by decide +kernel) (merge_factors (a:=25) (b:=529) (by decide +kernel) (by decide +kernel) h5 h23))
  have h1013 : 1026169 ∣ n :=
    ready 1013 prime1013 (by decide) (eligible_fourfold base (k:=253) (by decide +kernel) (merge_factors (a:=121) (b:=529) (by decide +kernel) (by decide +kernel) h11 h23))
  have h2531 : 6405961 ∣ n :=
    ready 2531 prime2531 (by decide) (eligible_double four (k:=1265) (by decide +kernel) (merge_factors (a:=25) (b:=64009) (by decide +kernel) (by decide +kernel) h5 (merge_factors (a:=121) (b:=529) (by decide +kernel) (by decide +kernel) h11 h23)))
  have h941 : 885481 ∣ n :=
    ready 941 prime941 (by decide) (eligible_fourfold base (k:=235) (by decide +kernel) (merge_factors (a:=25) (b:=2209) (by decide +kernel) (by decide +kernel) h5 h47))
  have h2027 : 4108729 ∣ n :=
    ready 2027 prime2027 (by decide) (eligible_double four (k:=1013) (by decide +kernel) h1013)
  have h2069 : 4280761 ∣ n :=
    ready 2069 prime2069 (by decide) (eligible_fourfold base (k:=517) (by decide +kernel) (merge_factors (a:=121) (b:=2209) (by decide +kernel) (by decide +kernel) h11 h47))
  have h5171 : 26739241 ∣ n :=
    ready 5171 prime5171 (by decide) (eligible_double four (k:=2585) (by decide +kernel) (merge_factors (a:=25) (b:=267289) (by decide +kernel) (by decide +kernel) h5 (merge_factors (a:=121) (b:=2209) (by decide +kernel) (by decide +kernel) h11 h47)))
  have h9221 : 85026841 ∣ n :=
    ready 9221 prime9221 (by decide) (eligible_fourfold base (k:=2305) (by decide +kernel) (merge_factors (a:=25) (b:=212521) (by decide +kernel) (by decide +kernel) h5 h461))
  have h26107655430964815029384959931 : 681609672101986601582666585446736251755131400146475524761 ∣ n :=
    ready 26107655430964815029384959931 prime26107655430964815029384959931 (by decide) (eligible_double four (k:=13053827715482407514692479965) (by decide +kernel) (merge_factors (a:=751239850650025) (b:=226828246502169206629672411293380437782049) (by decide +kernel) (by decide +kernel) (merge_factors (a:=3025) (b:=248343752281) (by decide +kernel) (by decide +kernel) (merge_factors (a:=25) (b:=121) (by decide +kernel) (by decide +kernel) h5 h11) (merge_factors (a:=529) (b:=469458889) (by decide +kernel) (by decide +kernel) h23 (merge_factors (a:=2209) (b:=212521) (by decide +kernel) (by decide +kernel) h47 h461))) (merge_factors (a:=15574270935731556889) (b:=14564293085576438746441) (by decide +kernel) (by decide +kernel) (merge_factors (a:=885481) (b:=17588486862769) (by decide +kernel) (by decide +kernel) h941 (merge_factors (a:=4108729) (b:=4280761) (by decide +kernel) (by decide +kernel) h2027 h2069)) (merge_factors (a:=6405961) (b:=2273553192967681) (by decide +kernel) (by decide +kernel) h2531 (merge_factors (a:=26739241) (b:=85026841) (by decide +kernel) (by decide +kernel) h5171 h9221)))))
  have h2441229053543855413741354541 : 5959599291866628082609238977181139275699567421461320681 ∣ n :=
    ready 2441229053543855413741354541 prime2441229053543855413741354541 (by decide) (eligible_fourfold base (k:=610307263385963853435338635) (by decide +kernel) (merge_factors (a:=1454049490621665025) (b:=256163877601178575971333559154155129) (by decide +kernel) (by decide +kernel) (merge_factors (a:=3025) (b:=480677517560881) (by decide +kernel) (by decide +kernel) (merge_factors (a:=25) (b:=121) (by decide +kernel) (by decide +kernel) h5 h11) (merge_factors (a:=529) (b:=908653152289) (by decide +kernel) (by decide +kernel) h23 (merge_factors (a:=885481) (b:=1026169) (by decide +kernel) (by decide +kernel) h941 h1013))) (merge_factors (a:=17588486862769) (b:=14564293085576438746441) (by decide +kernel) (by decide +kernel) (merge_factors (a:=4108729) (b:=4280761) (by decide +kernel) (by decide +kernel) h2027 h2069) (merge_factors (a:=6405961) (b:=2273553192967681) (by decide +kernel) (by decide +kernel) h2531 (merge_factors (a:=26739241) (b:=85026841) (by decide +kernel) (by decide +kernel) h5171 h9221)))))
  have h1134555455763169285290618581 : 1287216082201972777012272500806812284423428329622453561 ∣ n :=
    ready 1134555455763169285290618581 prime1134555455763169285290618581 (by decide) (eligible_fourfold base (k:=283638863940792321322654645) (by decide +kernel) (merge_factors (a:=1257483202634092225) (b:=63977797054545047416348799607776569) (by decide +kernel) (by decide +kernel) (merge_factors (a:=3025) (b:=415696926490609) (by decide +kernel) (by decide +kernel) (merge_factors (a:=25) (b:=121) (by decide +kernel) (by decide +kernel) h5 h11) (merge_factors (a:=2209) (b:=188183307601) (by decide +kernel) (by decide +kernel) h47 (merge_factors (a:=212521) (b:=885481) (by decide +kernel) (by decide +kernel) h461 h941))) (merge_factors (a:=4392784234609) (b:=14564293085576438746441) (by decide +kernel) (by decide +kernel) (merge_factors (a:=1026169) (b:=4280761) (by decide +kernel) (by decide +kernel) h1013 h2069) (merge_factors (a:=6405961) (b:=2273553192967681) (by decide +kernel) (by decide +kernel) h2531 (merge_factors (a:=26739241) (b:=85026841) (by decide +kernel) (by decide +kernel) h5171 h9221)))))
  have h1111524363862708623143588141 : 1235486411460399075332833900365063949823097240235835881 ∣ n :=
    ready 1111524363862708623143588141 prime1111524363862708623143588141 (by decide) (eligible_fourfold base (k:=277881090965677155785897035) (by decide +kernel) (merge_factors (a:=1257483202634092225) (b:=61406705516641507929531078017123641) (by decide +kernel) (by decide +kernel) (merge_factors (a:=3025) (b:=415696926490609) (by decide +kernel) (by decide +kernel) (merge_factors (a:=25) (b:=121) (by decide +kernel) (by decide +kernel) h5 h11) (merge_factors (a:=2209) (b:=188183307601) (by decide +kernel) (by decide +kernel) h47 (merge_factors (a:=212521) (b:=885481) (by decide +kernel) (by decide +kernel) h461 h941))) (merge_factors (a:=4216250329201) (b:=14564293085576438746441) (by decide +kernel) (by decide +kernel) (merge_factors (a:=1026169) (b:=4108729) (by decide +kernel) (by decide +kernel) h1013 h2027) (merge_factors (a:=6405961) (b:=2273553192967681) (by decide +kernel) (by decide +kernel) h2531 (merge_factors (a:=26739241) (b:=85026841) (by decide +kernel) (by decide +kernel) h5171 h9221)))))
  have h90863054477753620754013587 : 8256094669027222310783436688199238005406369380606569 ∣ n :=
    ready 90863054477753620754013587 prime90863054477753620754013587 (by decide) (eligible_double four (k:=45431527238876810377006793) (by decide +kernel) (merge_factors (a:=50299328105363689) (b:=41034815871361661134984647434422441) (by decide +kernel) (by decide +kernel) (merge_factors (a:=267289) (b:=188183307601) (by decide +kernel) (by decide +kernel) (merge_factors (a:=121) (b:=2209) (by decide +kernel) (by decide +kernel) h11 h47) (merge_factors (a:=212521) (b:=885481) (by decide +kernel) (by decide +kernel) h461 h941)) (merge_factors (a:=4216250329201) (b:=9732537839881523085241) (by decide +kernel) (by decide +kernel) (merge_factors (a:=1026169) (b:=4108729) (by decide +kernel) (by decide +kernel) h1013 h2027) (merge_factors (a:=4280761) (b:=2273553192967681) (by decide +kernel) (by decide +kernel) h2069 (merge_factors (a:=26739241) (b:=85026841) (by decide +kernel) (by decide +kernel) h5171 h9221)))))
  have h52147873828646779830164279 : 2719400744848463759540222503757887357587412127589841 ∣ n :=
    ready 52147873828646779830164279 prime52147873828646779830164279 (by decide) (eligible_double four (k:=26073936914323389915082139) (by decide +kernel) (merge_factors (a:=219903674113532161) (b:=3091581752568272154506215126393561) (by decide +kernel) (by decide +kernel) (merge_factors (a:=1168561) (b:=188183307601) (by decide +kernel) (by decide +kernel) (merge_factors (a:=529) (b:=2209) (by decide +kernel) (by decide +kernel) h23 h47) (merge_factors (a:=212521) (b:=885481) (by decide +kernel) (by decide +kernel) h461 h941)) (merge_factors (a:=4216250329201) (b:=733253841963919152361) (by decide +kernel) (by decide +kernel) (merge_factors (a:=1026169) (b:=4108729) (by decide +kernel) (by decide +kernel) h1013 h2027) (merge_factors (a:=4280761) (b:=171290535015601) (by decide +kernel) (by decide +kernel) h2069 (merge_factors (a:=6405961) (b:=26739241) (by decide +kernel) (by decide +kernel) h2531 h5171)))))
  have h25999320650642640709115291 : 675964674294932866218476644135130504060975930014681 ∣ n :=
    ready 25999320650642640709115291 prime25999320650642640709115291 (by decide) (eligible_double four (k:=12999660325321320354557645) (by decide +kernel) (merge_factors (a:=659699447698225) (b:=256163877601178575971333559154155129) (by decide +kernel) (by decide +kernel) (merge_factors (a:=3025) (b:=218082462049) (by decide +kernel) (by decide +kernel) (merge_factors (a:=25) (b:=121) (by decide +kernel) (by decide +kernel) h5 h11) (merge_factors (a:=212521) (b:=1026169) (by decide +kernel) (by decide +kernel) h461 h1013)) (merge_factors (a:=17588486862769) (b:=14564293085576438746441) (by decide +kernel) (by decide +kernel) (merge_factors (a:=4108729) (b:=4280761) (by decide +kernel) (by decide +kernel) h2027 h2069) (merge_factors (a:=6405961) (b:=2273553192967681) (by decide +kernel) (by decide +kernel) h2531 (merge_factors (a:=26739241) (b:=85026841) (by decide +kernel) (by decide +kernel) h5171 h9221)))))
  have h2829929018821482871888541 : 8008498251567920758569551383971721065151927108681 ∣ n :=
    ready 2829929018821482871888541 prime2829929018821482871888541 (by decide) (eligible_fourfold base (k:=707482254705370717972135) (by decide +kernel) (merge_factors (a:=751239850650025) (b:=666273414928535368393563526904329) (by decide +kernel) (by decide +kernel) (merge_factors (a:=3025) (b:=248343752281) (by decide +kernel) (by decide +kernel) (merge_factors (a:=25) (b:=121) (by decide +kernel) (by decide +kernel) h5 h11) (merge_factors (a:=529) (b:=469458889) (by decide +kernel) (by decide +kernel) h23 (merge_factors (a:=2209) (b:=212521) (by decide +kernel) (by decide +kernel) h47 h461))) (merge_factors (a:=908653152289) (b:=733253841963919152361) (by decide +kernel) (by decide +kernel) (merge_factors (a:=885481) (b:=1026169) (by decide +kernel) (by decide +kernel) h941 h1013) (merge_factors (a:=4280761) (b:=171290535015601) (by decide +kernel) (by decide +kernel) h2069 (merge_factors (a:=6405961) (b:=26739241) (by decide +kernel) (by decide +kernel) h2531 h5171)))))
  have h1205557878376039721413871 : 1453369798114538181324240837132497711911271204641 ∣ n :=
    ready 1205557878376039721413871 prime1205557878376039721413871 (by decide) (eligible_double four (k:=602778939188019860706935) (by decide +kernel) (merge_factors (a:=5916983275225) (b:=61406705516641507929531078017123641) (by decide +kernel) (by decide +kernel) (merge_factors (a:=3025) (b:=1956027529) (by decide +kernel) (by decide +kernel) (merge_factors (a:=25) (b:=121) (by decide +kernel) (by decide +kernel) h5 h11) (merge_factors (a:=2209) (b:=885481) (by decide +kernel) (by decide +kernel) h47 h941)) (merge_factors (a:=4216250329201) (b:=14564293085576438746441) (by decide +kernel) (by decide +kernel) (merge_factors (a:=1026169) (b:=4108729) (by decide +kernel) (by decide +kernel) h1013 h2027) (merge_factors (a:=6405961) (b:=2273553192967681) (by decide +kernel) (by decide +kernel) h2531 (merge_factors (a:=26739241) (b:=85026841) (by decide +kernel) (by decide +kernel) h5171 h9221)))))
  have h548629992034900603723391 : 300994868160215099884336401226001173732840538881 ∣ n :=
    ready 548629992034900603723391 prime548629992034900603723391 (by decide) (eligible_double four (k:=274314996017450301861695) (by decide +kernel) (merge_factors (a:=1420113139225) (b:=52987832420957209858170640989623209) (by decide +kernel) (by decide +kernel) (merge_factors (a:=3025) (b:=469458889) (by decide +kernel) (by decide +kernel) (merge_factors (a:=25) (b:=121) (by decide +kernel) (by decide +kernel) h5 h11) (merge_factors (a:=2209) (b:=212521) (by decide +kernel) (by decide +kernel) h47 h461)) (merge_factors (a:=3638201463649) (b:=14564293085576438746441) (by decide +kernel) (by decide +kernel) (merge_factors (a:=885481) (b:=4108729) (by decide +kernel) (by decide +kernel) h941 h2027) (merge_factors (a:=6405961) (b:=2273553192967681) (by decide +kernel) (by decide +kernel) h2531 (merge_factors (a:=26739241) (b:=85026841) (by decide +kernel) (by decide +kernel) h5171 h9221)))))
  have h482404013215973911472381 : 232713631966877532241811396566585865327325809161 ∣ n :=
    ready 482404013215973911472381 prime482404013215973911472381 (by decide) (eligible_fourfold base (k:=120601003303993477868095) (by decide +kernel) (merge_factors (a:=4827696914440264225) (b:=3012741324838571574961059169) (by decide +kernel) (by decide +kernel) (merge_factors (a:=5313025) (b:=908653152289) (by decide +kernel) (by decide +kernel) (merge_factors (a:=25) (b:=212521) (by decide +kernel) (by decide +kernel) h5 h461) (merge_factors (a:=885481) (b:=1026169) (by decide +kernel) (by decide +kernel) h941 h1013)) (merge_factors (a:=17588486862769) (b:=171290535015601) (by decide +kernel) (by decide +kernel) (merge_factors (a:=4108729) (b:=4280761) (by decide +kernel) (by decide +kernel) h2027 h2069) (merge_factors (a:=6405961) (b:=26739241) (by decide +kernel) (by decide +kernel) h2531 h5171))))
  have h236243222925124043176109 : 55810860378049854275036702428907189208388379881 ∣ n :=
    ready 236243222925124043176109 prime236243222925124043176109 (by decide) (eligible_fourfold base (k:=59060805731281010794027) (by decide +kernel) (merge_factors (a:=58291043198615161) (b:=59840733365207395594225783489) (by decide +kernel) (by decide +kernel) (merge_factors (a:=267289) (b:=218082462049) (by decide +kernel) (by decide +kernel) (merge_factors (a:=121) (b:=2209) (by decide +kernel) (by decide +kernel) h11 h47) (merge_factors (a:=212521) (b:=1026169) (by decide +kernel) (by decide +kernel) h461 h1013)) (merge_factors (a:=26320357733569) (b:=2273553192967681) (by decide +kernel) (by decide +kernel) (merge_factors (a:=4108729) (b:=6405961) (by decide +kernel) (by decide +kernel) h2027 h2531) (merge_factors (a:=26739241) (b:=85026841) (by decide +kernel) (by decide +kernel) h5171 h9221))))
  have h224131856136540751736591 : 50235088935211000231358104770585378182248301281 ∣ n :=
    ready 224131856136540751736591 prime224131856136540751736591 (by decide) (eligible_double four (k:=112065928068270375868295) (by decide +kernel) (merge_factors (a:=1420113139225) (b:=8843501187980320693690759501266649) (by decide +kernel) (by decide +kernel) (merge_factors (a:=3025) (b:=469458889) (by decide +kernel) (by decide +kernel) (merge_factors (a:=25) (b:=121) (by decide +kernel) (by decide +kernel) h5 h11) (merge_factors (a:=2209) (b:=212521) (by decide +kernel) (by decide +kernel) h47 h461)) (merge_factors (a:=908653152289) (b:=9732537839881523085241) (by decide +kernel) (by decide +kernel) (merge_factors (a:=885481) (b:=1026169) (by decide +kernel) (by decide +kernel) h941 h1013) (merge_factors (a:=4280761) (b:=2273553192967681) (by decide +kernel) (by decide +kernel) h2069 (merge_factors (a:=26739241) (b:=85026841) (by decide +kernel) (by decide +kernel) h5171 h9221)))))
  have h223734067395616108319981 : 50056932913386090926795878147700939810283840361 ∣ n :=
    ready 223734067395616108319981 prime223734067395616108319981 (by decide) (eligible_fourfold base (k:=55933516848904027079995) (by decide +kernel) (merge_factors (a:=50180370335160025) (b:=62346257833305281504653521601) (by decide +kernel) (by decide +kernel) (merge_factors (a:=55225) (b:=908653152289) (by decide +kernel) (by decide +kernel) (merge_factors (a:=25) (b:=2209) (by decide +kernel) (by decide +kernel) h5 h47) (merge_factors (a:=885481) (b:=1026169) (by decide +kernel) (by decide +kernel) h941 h1013)) (merge_factors (a:=27422388016321) (b:=2273553192967681) (by decide +kernel) (by decide +kernel) (merge_factors (a:=4280761) (b:=6405961) (by decide +kernel) (by decide +kernel) h2069 h2531) (merge_factors (a:=26739241) (b:=85026841) (by decide +kernel) (by decide +kernel) h5171 h9221))))
  have h110835013450896450223517 : 12284400206660397047662328025610543679259849289 ∣ n :=
    ready 110835013450896450223517 prime110835013450896450223517 (by decide) (eligible_fourfold base (k:=27708753362724112555879) (by decide +kernel) (merge_factors (a:=254842659934441489) (b:=3012741324838571574961059169) (by decide +kernel) (by decide +kernel) (merge_factors (a:=1168561) (b:=218082462049) (by decide +kernel) (by decide +kernel) (merge_factors (a:=529) (b:=2209) (by decide +kernel) (by decide +kernel) h23 h47) (merge_factors (a:=212521) (b:=1026169) (by decide +kernel) (by decide +kernel) h461 h1013)) (merge_factors (a:=17588486862769) (b:=171290535015601) (by decide +kernel) (by decide +kernel) (merge_factors (a:=4108729) (b:=4280761) (by decide +kernel) (by decide +kernel) h2027 h2069) (merge_factors (a:=6405961) (b:=26739241) (by decide +kernel) (by decide +kernel) h2531 h5171))))
  have h107422554717861128261891 : 11539605262111868145752423648663121414682895881 ∣ n :=
    ready 107422554717861128261891 prime107422554717861128261891 (by decide) (eligible_double four (k:=53711277358930564130945) (by decide +kernel) (merge_factors (a:=340081417225) (b:=8482972516017534178687884644645689) (by decide +kernel) (by decide +kernel) (merge_factors (a:=3025) (b:=112423609) (by decide +kernel) (by decide +kernel) (merge_factors (a:=25) (b:=121) (by decide +kernel) (by decide +kernel) h5 h11) (merge_factors (a:=529) (b:=212521) (by decide +kernel) (by decide +kernel) h23 h461)) (merge_factors (a:=3638201463649) (b:=2331639025704031071961) (by decide +kernel) (by decide +kernel) (merge_factors (a:=885481) (b:=4108729) (by decide +kernel) (by decide +kernel) h941 h2027) (merge_factors (a:=4280761) (b:=544678627399201) (by decide +kernel) (by decide +kernel) h2069 (merge_factors (a:=6405961) (b:=85026841) (by decide +kernel) (by decide +kernel) h2531 h9221)))))
  have h87788546889934396561397 : 7706828965046210211008114900621816537590591609 ∣ n :=
    ready 87788546889934396561397 prime87788546889934396561397 (by decide) (eligible_fourfold base (k:=21947136722483599140349) (by decide +kernel) (merge_factors (a:=12045425336232409) (b:=39988360466318570464499168689) (by decide +kernel) (by decide +kernel) (merge_factors (a:=64009) (b:=188183307601) (by decide +kernel) (by decide +kernel) (merge_factors (a:=121) (b:=529) (by decide +kernel) (by decide +kernel) h11 h23) (merge_factors (a:=212521) (b:=885481) (by decide +kernel) (by decide +kernel) h461 h941)) (merge_factors (a:=17588486862769) (b:=2273553192967681) (by decide +kernel) (by decide +kernel) (merge_factors (a:=4108729) (b:=4280761) (by decide +kernel) (by decide +kernel) h2027 h2069) (merge_factors (a:=26739241) (b:=85026841) (by decide +kernel) (by decide +kernel) h5171 h9221))))
  have h53684779442127934350911 : 2882055543749922086187441300741467018886529921 ∣ n :=
    ready 53684779442127934350911 prime53684779442127934350911 (by decide) (eligible_double four (k:=26842389721063967175455) (by decide +kernel) (merge_factors (a:=340081417225) (b:=2118651150706020531071766450868729) (by decide +kernel) (by decide +kernel) (merge_factors (a:=3025) (b:=112423609) (by decide +kernel) (by decide +kernel) (merge_factors (a:=25) (b:=121) (by decide +kernel) (by decide +kernel) h5 h11) (merge_factors (a:=529) (b:=212521) (by decide +kernel) (by decide +kernel) h23 h461)) (merge_factors (a:=908653152289) (b:=2331639025704031071961) (by decide +kernel) (by decide +kernel) (merge_factors (a:=885481) (b:=1026169) (by decide +kernel) (by decide +kernel) h941 h1013) (merge_factors (a:=4280761) (b:=544678627399201) (by decide +kernel) (by decide +kernel) h2069 (merge_factors (a:=6405961) (b:=85026841) (by decide +kernel) (by decide +kernel) h2531 h9221)))))
  have h51331333959807780274661 : 2634905846093315491769885581997929400598664921 ∣ n :=
    ready 51331333959807780274661 prime51331333959807780274661 (by decide) (eligible_fourfold base (k:=12832833489951945068665) (by decide +kernel) (merge_factors (a:=2641403367322225) (b:=62346257833305281504653521601) (by decide +kernel) (by decide +kernel) (merge_factors (a:=3025) (b:=873191195809) (by decide +kernel) (by decide +kernel) (merge_factors (a:=25) (b:=121) (by decide +kernel) (by decide +kernel) h5 h11) (merge_factors (a:=212521) (b:=4108729) (by decide +kernel) (by decide +kernel) h461 h2027)) (merge_factors (a:=27422388016321) (b:=2273553192967681) (by decide +kernel) (by decide +kernel) (merge_factors (a:=4280761) (b:=6405961) (by decide +kernel) (by decide +kernel) h2069 h2531) (merge_factors (a:=26739241) (b:=85026841) (by decide +kernel) (by decide +kernel) h5171 h9221))))
  have h46256768514003537908309 : 2139688633358109072607346352882447202891239481 ∣ n :=
    ready 46256768514003537908309 prime46256768514003537908309 (by decide) (eligible_fourfold base (k:=11564192128500884477077) (by decide +kernel) (merge_factors (a:=13959240313294441) (b:=9580072882441897882267247569) (by decide +kernel) (by decide +kernel) (merge_factors (a:=64009) (b:=218082462049) (by decide +kernel) (by decide +kernel) (merge_factors (a:=121) (b:=529) (by decide +kernel) (by decide +kernel) h11 h23) (merge_factors (a:=212521) (b:=1026169) (by decide +kernel) (by decide +kernel) h461 h1013)) (merge_factors (a:=17588486862769) (b:=544678627399201) (by decide +kernel) (by decide +kernel) (merge_factors (a:=4108729) (b:=4280761) (by decide +kernel) (by decide +kernel) h2027 h2069) (merge_factors (a:=6405961) (b:=85026841) (by decide +kernel) (by decide +kernel) h2531 h9221))))
  exact (merge_factors (a:=7314571547652125567294171802878383118031665285493403833400739009774827594850278374461846286162530444157757406511901947514548616373753465431305779484402460250520525768553507854443882784370795441567513453954195390747572679382496200) (b:=38084369339565320602458297882974308982373583304619562291902357095566091515538906776285224411607658269778235883330967901392392873382621528498670560179386573986426175586935630470300343888198927423141453929803736103540676266597659581390911987916049757266439507189905133822337544745813084310988474415845354802232798323502224721685613815563742968526943949698389091191310026056798594499589808667198701057633620375275495663791714074342679188450644990740425722892128093776282190213898329662159740062796395575485753451443625263609316107765105609355091825450195350135288593493496419103114426504646903408200055363043525798736971715897851592332383823992485287985198323877853477276361512998522486836024838428663230470749576891102373254089468192044396778551309527024026525649462785401936599640649267824582407028937934709340152689) (by decide +kernel) (by decide +kernel) (merge_factors (a:=39506793804366332594645481800) (b:=185147182124501112797900580119892910112383671630760330480155983479030858244303653770079781246076773538138510552674795596300747848550502278356794057753009154422199632545017157461024635683926267747776209) (by decide +kernel) (by decide +kernel) (merge_factors (a:=12801800) (b:=3086034292393751862601) (by decide +kernel) (by decide +kernel) (merge_factors (a:=200) (b:=64009) (by decide +kernel) (by decide +kernel) (merge_factors (a:=8) (b:=25) (by decide +kernel) (by decide +kernel) base h5) (merge_factors (a:=121) (b:=529) (by decide +kernel) (by decide +kernel) h11 h23)) (merge_factors (a:=469458889) (b:=6573598593409) (by decide +kernel) (by decide +kernel) (merge_factors (a:=2209) (b:=212521) (by decide +kernel) (by decide +kernel) h47 h461) (merge_factors (a:=1026169) (b:=6405961) (by decide +kernel) (by decide +kernel) h1013 h2531))) (merge_factors (a:=416444183949821610960181249) (b:=444590630053822421484938822238738240069182378407486010925596244962107908045562214034059870484771201473290149198299946904953904518226098063270781533625589073020749683150905041) (by decide +kernel) (by decide +kernel) (merge_factors (a:=3638201463649) (b:=114464300042401) (by decide +kernel) (by decide +kernel) (merge_factors (a:=885481) (b:=4108729) (by decide +kernel) (by decide +kernel) h941 h2027) (merge_factors (a:=4280761) (b:=26739241) (by decide +kernel) (by decide +kernel) h2069 h5171)) (merge_factors (a:=57955117213877750556899740116792557246919528494361751154245110001) (b:=7671292051970212285906112507797278016903211202315293903035190987110460790850907279782407665737158930651395041) (by decide +kernel) (by decide +kernel) (merge_factors (a:=85026841) (b:=681609672101986601582666585446736251755131400146475524761) (by decide +kernel) (by decide +kernel) h9221 h26107655430964815029384959931) (merge_factors (a:=5959599291866628082609238977181139275699567421461320681) (b:=1287216082201972777012272500806812284423428329622453561) (by decide +kernel) (by decide +kernel) h2441229053543855413741354541 h1134555455763169285290618581)))) (merge_factors (a:=15286849201806812571493409357818605841656509789641080539375888055094046411411069070529772833080851812021655393799858799527580987376495068832553167181943009488683359428721167184014826550897569147783652817456231529851772551546704144092497627079522920030671295063035840556048197979702852585900106929362750673569505933625401702857690280492971768791585224496803501173365911242068723096646286302003279490409) (b:=2491315825570123361278249360252609085400964666507792908177767091382930417021215679634991710314764849184342495831104924428500466040454514373392214378765120378694096990631091477479508377057851727922595591217471339903320399086885626269179940146601986159877459617066885776009355362254350112316014712414157258490228037135052242299135169801470265556993023284339360049420730201804944776728455631175325966999706996778654921) (by decide +kernel) (by decide +kernel) (merge_factors (a:=18750370340539980368637638496055193301546668868151911565231832092928272491961648292131366459288178383322231889059082835559140468591674984037965131066224802477824016007669457862022374193622466291538823261645369) (b:=815282521047345671532717063982025124341596873026769409934316647105863941813124976086028822770446278543665104398773811217482876146292803157285476153635864109467180723623296819047567198737194161) (by decide +kernel) (by decide +kernel) (merge_factors (a:=10200292775313774105529427284328601530655864286793886971088272199774077245648295408612451355656334514502289) (b:=1838218838768889640693238595731563412046443050394792584355116165528425178072336074679674010972276455721) (by decide +kernel) (by decide +kernel) (merge_factors (a:=1235486411460399075332833900365063949823097240235835881) (b:=8256094669027222310783436688199238005406369380606569) (by decide +kernel) (by decide +kernel) h1111524363862708623143588141 h90863054477753620754013587) (merge_factors (a:=2719400744848463759540222503757887357587412127589841) (b:=675964674294932866218476644135130504060975930014681) (by decide +kernel) (by decide +kernel) h52147873828646779830164279 h25999320650642640709115291)) (merge_factors (a:=11639309487081901001035187882774824142964786401561303067972744170660688609255112991201358998588521) (b:=70045608972955120979309749749273252623739578276860792608859808995471210129395285293206606488841) (by decide +kernel) (by decide +kernel) (merge_factors (a:=8008498251567920758569551383971721065151927108681) (b:=1453369798114538181324240837132497711911271204641) (by decide +kernel) (by decide +kernel) h2829929018821482871888541 h1205557878376039721413871) (merge_factors (a:=300994868160215099884336401226001173732840538881) (b:=232713631966877532241811396566585865327325809161) (by decide +kernel) (by decide +kernel) h548629992034900603723391 h482404013215973911472381))) (merge_factors (a:=1724027090185789113064839514475902452999310338469516883933156230168524583306444127212276469931671980641116374623262413469827178704790309387369134655364921418819446354563610488549743200569) (b:=1445056078151096613098812563339655911457163154658838514156388714987554336144186546956574310655918103457229415166236829377985282584276632467881501680210012582941752790826463193262438390788657177381459780186335243042764705166344209) (by decide +kernel) (by decide +kernel) (merge_factors (a:=2803663534641978255822322098838686362601752288934460458319886769559608007845217367011966927561) (b:=614919397025985726249697407201140264191775264219621673963563281811055401147587678924995353329) (by decide +kernel) (by decide +kernel) (merge_factors (a:=55810860378049854275036702428907189208388379881) (b:=50235088935211000231358104770585378182248301281) (by decide +kernel) (by decide +kernel) h236243222925124043176109 h224131856136540751736591) (merge_factors (a:=50056932913386090926795878147700939810283840361) (b:=12284400206660397047662328025610543679259849289) (by decide +kernel) (by decide +kernel) h223734067395616108319981 h110835013450896450223517)) (merge_factors (a:=88933764079243410090058162777004354884620570512895542924484428358786989745114911800139262529) (b:=16248677800969899066628174914910582097778614090928538623255111325459365209047584564931784294247805957587944060457911657268060012955795921) (by decide +kernel) (by decide +kernel) (merge_factors (a:=11539605262111868145752423648663121414682895881) (b:=7706828965046210211008114900621816537590591609) (by decide +kernel) (by decide +kernel) h107422554717861128261891 h87788546889934396561397) (merge_factors (a:=2882055543749922086187441300741467018886529921) (b:=5637878088854698303974981723485910240591272167064948361453876034720764718536196255484946001) (by decide +kernel) (by decide +kernel) h53684779442127934350911 (merge_factors (a:=2634905846093315491769885581997929400598664921) (b:=2139688633358109072607346352882447202891239481) (by decide +kernel) (by decide +kernel) h51331333959807780274661 h46256768514003537908309))))))

private theorem phiFive : divisorFive.totient = 94275100788596000206583679279637981347156013291353437988600007304119673046139708104215294590995921580701744572096775847824210788471845645183167420456177923351134728930943881035100794169072187927416842313800060408041521683953323709642007103150790908086620651659743985659911320784937460678694168414695002767163338373209722278186958819374198692445780343642183066325931338918249939252979303495190532815282007246049202737884288919312594294970477462998414583500280343925164619067392939888089523684057423186055116421333416910213231318784530095799398447442740184663979650770237421280257519243674948199140046676866844949598030271382506753799547522803480227650479604776646142618383447123934804607958566682841037327113782650397626342179342412064259016731186821517162588256311039652850781642670711176341064184446471872445175764463865355867865032996208047851590667968597468601252927756006064266253428218026187943358290942409630330267355941425541984060551416373660265467707320089262712232642905141056791794450499776550477310045657759744000000000000000000000 := by
  exact (combine_totients (a:=7314571547652125567294171802878383118031665285493403833400739009774827594850278374461846286162530444157757406511901947514548616373753465431305779484402460250520525768553507854443882784370795441567513453954195390747572679382496200) (b:=38084369339565320602458297882974308982373583304619562291902357095566091515538906776285224411607658269778235883330967901392392873382621528498670560179386573986426175586935630470300343888198927423141453929803736103540676266597659581390911987916049757266439507189905133822337544745813084310988474415845354802232798323502224721685613815563742968526943949698389091191310026056798594499589808667198701057633620375275495663791714074342679188450644990740425722892128093776282190213898329662159740062796395575485753451443625263609316107765105609355091825450195350135288593493496419103114426504646903408200055363043525798736971715897851592332383823992485287985198323877853477276361512998522486836024838428663230470749576891102373254089468192044396778551309527024026525649462785401936599640649267824582407028937934709340152689) (u:=2475427647180569476247190538665385237446396948663214647591711122247446416451668639216916336344473778089927246802209949087466503420225557713383128519848146994369165722197790406093277422335875638166147215521289364972830720000000000) (v:=38084369339565320602454193846572236263147768465110123204671583337569049548352184561192024300411449795673004763266575893649621488606854984282914739526098255695201467767956898617950889679363167752597238437554041306958223152914027339047520574161774490584101746557981921970168410544895050509992522993588033171501977863070383744625832109800772298627488037795681845280975248517561267422320152955038451436401684085343482858265198137421295334003726093062146661409761476963534076272716720907165096731787481694566574575611516174695711781485337183024455914778773991219418488127814133640240711181009806908631061712208031410011967798019241666728526212008063641060068318986267887931338010115076759052825523777616629009173874165921832730459807945629732035585900192873741139532188341402981372035527233555894360005800755200000000000) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=39506793804366332594645481800) (b:=185147182124501112797900580119892910112383671630760330480155983479030858244303653770079781246076773538138510552674795596300747848550502278356794057753009154422199632545017157461024635683926267747776209) (u:=13401402772010946751393280000) (v:=184714069809956119811943219635218212766605361052516464048272212484277974477437760952753985943318660732066918413616213931335758680460731506682031178110094598680587185049679446040281008477842711424000000) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=12801800) (b:=3086034292393751862601) (u:=4452800) (v:=3009657467663256097600) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=200) (b:=64009) (u:=80) (v:=55660) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=8) (b:=25) (u:=4) (v:=20) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime5 (by decide +kernel) (by decide +kernel))) (combine_totients (a:=121) (b:=529) (u:=110) (v:=506) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime11 (by decide +kernel) (by decide +kernel)) (square_totient prime23 (by decide +kernel) (by decide +kernel)))) (combine_totients (a:=469458889) (b:=6573598593409) (u:=458473720) (v:=6564514685080) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=2209) (b:=212521) (u:=2162) (v:=212060) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime47 (by decide +kernel) (by decide +kernel)) (square_totient prime461 (by decide +kernel) (by decide +kernel))) (combine_totients (a:=1026169) (b:=6405961) (u:=1025156) (v:=6403430) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime1013 (by decide +kernel) (by decide +kernel)) (square_totient prime2531 (by decide +kernel) (by decide +kernel))))) (combine_totients (a:=416444183949821610960181249) (b:=444590630053822421484938822238738240069182378407486010925596244962107908045562214034059870484771201473290149198299946904953904518226098063270781533625589073020749683150905041) (u:=415515063490120797209195200) (v:=444542415041345052173423265978967007913793370918010620439751996552805644255590799447965775192215706888725326482099551120522550185960079470088524389752419992196840258415120000) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=3638201463649) (b:=114464300042401) (u:=3632542187080) (v:=114386851436440) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=885481) (b:=4108729) (u:=884540) (v:=4106702) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime941 (by decide +kernel) (by decide +kernel)) (square_totient prime2027 (by decide +kernel) (by decide +kernel))) (combine_totients (a:=4280761) (b:=26739241) (u:=4278692) (v:=26734070) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime2069 (by decide +kernel) (by decide +kernel)) (square_totient prime5171 (by decide +kernel) (by decide +kernel)))) (combine_totients (a:=57955117213877750556899740116792557246919528494361751154245110001) (b:=7671292051970212285906112507797278016903211202315293903035190987110460790850907279782407665737158930651395041) (u:=57948832091091298138446546345988542163421391550182461146302304600) (v:=7671292051970212285906112497893392828093256454424530523780736247541364768048916452671145634276284969667577200) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=85026841) (b:=681609672101986601582666585446736251755131400146475524761) (u:=85017620) (v:=681609672101986601582666585420628596324166585117090564830) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime9221 (by decide +kernel) (by decide +kernel)) (square_totient prime26107655430964815029384959931 (by decide +kernel) (by decide +kernel))) (combine_totients (a:=5959599291866628082609238977181139275699567421461320681) (b:=1287216082201972777012272500806812284423428329622453561) (u:=5959599291866628082609238974739910222155712007719966140) (v:=1287216082201972777012272499672256828660259044331834980) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime2441229053543855413741354541 (by decide +kernel) (by decide +kernel)) (square_totient prime1134555455763169285290618581 (by decide +kernel) (by decide +kernel)))))) (combine_totients (a:=15286849201806812571493409357818605841656509789641080539375888055094046411411069070529772833080851812021655393799858799527580987376495068832553167181943009488683359428721167184014826550897569147783652817456231529851772551546704144092497627079522920030671295063035840556048197979702852585900106929362750673569505933625401702857690280492971768791585224496803501173365911242068723096646286302003279490409) (b:=2491315825570123361278249360252609085400964666507792908177767091382930417021215679634991710314764849184342495831104924428500466040454514373392214378765120378694096990631091477479508377057851727922595591217471339903320399086885626269179940146601986159877459617066885776009355362254350112316014712414157258490228037135052242299135169801470265556993023284339360049420730201804944776728455631175325966999706996778654921) (u:=15286849201806812571493330659978713075138001227011987909045440286013475445355068703948204184549203593227369625025109844939890747940689623635426046630777435149394285769341382698293045783602500901711241144184809391386812944314540661800322199325792532890337993926651116837071519704715744245791527818609023758911305157417570013270474269445243667003779557053564609843523486974353325256468361820796384000000) (v:=2491315825570123361277993717302481220770618562739983638242419164757012384152083858777147215611624947428182232888676276299076333190672218984372304970982644849701652001188298913730103581672530312635161562681472044558575554560161971266512645038566856842920755126372156843721747853984824530872548273530314915810640583063908891831395246472253281060212008091058860290526092955446340531998421328211963952923487098572800000) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=18750370340539980368637638496055193301546668868151911565231832092928272491961648292131366459288178383322231889059082835559140468591674984037965131066224802477824016007669457862022374193622466291538823261645369) (b:=815282521047345671532717063982025124341596873026769409934316647105863941813124976086028822770446278543665104398773811217482876146292803157285476153635864109467180723623296819047567198737194161) (u:=18750370340539980368637637192079076442679416654562918307351932464577801018568083118390184701650454212236442447782078421132345984457668871864266537712673164566604392254779068584377328013223694654614292625682400) (v:=815282521047345671532712923544820586837076253988484164475496023201190421865632726764491582651278898427141442304742737367670889831767146644799251682154583036447623051640755940669953239853160000) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=10200292775313774105529427284328601530655864286793886971088272199774077245648295408612451355656334514502289) (b:=1838218838768889640693238595731563412046443050394792584355116165528425178072336074679674010972276455721) (u:=10200292775313774105529427162891682044624514602575306239757856151702634033710680080585946970477200489360680) (v:=1838218838768889640693238489778870921380326198636932842824869318973332445135619700538929194875216207180) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=1235486411460399075332833900365063949823097240235835881) (b:=8256094669027222310783436688199238005406369380606569) (u:=1235486411460399075332833899253539585960388617092247740) (v:=8256094669027222310783436597336183527652748626592982) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime1111524363862708623143588141 (by decide +kernel) (by decide +kernel)) (square_totient prime90863054477753620754013587 (by decide +kernel) (by decide +kernel))) (combine_totients (a:=2719400744848463759540222503757887357587412127589841) (b:=675964674294932866218476644135130504060975930014681) (u:=2719400744848463759540222451610013528940632297425562) (v:=675964674294932866218476618135809853418335220899390) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime52147873828646779830164279 (by decide +kernel) (by decide +kernel)) (square_totient prime25999320650642640709115291 (by decide +kernel) (by decide +kernel)))) (combine_totients (a:=11639309487081901001035187882774824142964786401561303067972744170660688609255112991201358998588521) (b:=70045608972955120979309749749273252623739578276860792608859808995471210129395285293206606488841) (u:=11639309487081901001035174115133296241466929695617440719302975567666211017130300041136593290107800) (v:=70045608972955120979309476874462842322198412090345712473857390282246174624747450840297580722200) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=8008498251567920758569551383971721065151927108681) (b:=1453369798114538181324240837132497711911271204641) (u:=8008498251567920758569548554042702243669055220140) (v:=1453369798114538181324239631574619335871549790770) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime2829929018821482871888541 (by decide +kernel) (by decide +kernel)) (square_totient prime1205557878376039721413871 (by decide +kernel) (by decide +kernel))) (combine_totients (a:=300994868160215099884336401226001173732840538881) (b:=232713631966877532241811396566585865327325809161) (u:=300994868160215099884335852596009138832236815490) (v:=232713631966877532241810914162572649353414336780) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime548629992034900603723391 (by decide +kernel) (by decide +kernel)) (square_totient prime482404013215973911472381 (by decide +kernel) (by decide +kernel))))) (combine_totients (a:=1724027090185789113064839514475902452999310338469516883933156230168524583306444127212276469931671980641116374623262413469827178704790309387369134655364921418819446354563610488549743200569) (b:=1445056078151096613098812563339655911457163154658838514156388714987554336144186546956574310655918103457229415166236829377985282584276632467881501680210012582941752790826463193262438390788657177381459780186335243042764705166344209) (u:=1724027090185789113064801264182192597155808698126353166470376032063366025045912612061096850264091679862242494324899770432116325495997196156876151556715228710317175617186320261141412284800) (v:=1445056078151096613098696341772226956449600587292891484361497621569277547614818041939091202966207744254088811865428061267147320974495635045201281127953309220150628585591132520312780706276052374968586399281591639922383495875936000) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=2803663534641978255822322098838686362601752288934460458319886769559608007845217367011966927561) (b:=614919397025985726249697407201140264191775264219621673963563281811055401147587678924995353329) (u:=2803663534641978255822297722147643268484892458027375481825418079689098414378093679816030010680) (v:=614919397025985726249689110701483746745431538677752008504664204155134807403297370751159233360) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=55810860378049854275036702428907189208388379881) (b:=50235088935211000231358104770585378182248301281) (u:=55810860378049854275036466185684264084345203772) (v:=50235088935211000231357880638729241641496564690) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime236243222925124043176109 (by decide +kernel) (by decide +kernel)) (square_totient prime224131856136540751736591 (by decide +kernel) (by decide +kernel))) (combine_totients (a:=50056932913386090926795878147700939810283840361) (b:=12284400206660397047662328025610543679259849289) (u:=50056932913386090926795654413633544194175520380) (v:=12284400206660397047662217190597092782809625772) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime223734067395616108319981 (by decide +kernel) (by decide +kernel)) (square_totient prime110835013450896450223517 (by decide +kernel) (by decide +kernel)))) (combine_totients (a:=88933764079243410090058162777004354884620570512895542924484428358786989745114911800139262529) (b:=16248677800969899066628174914910582097778614090928538623255111325459365209047584564931784294247805957587944060457911657268060012955795921) (u:=88933764079243410090056321844570511769616160089343830544411704340020567656256794956662105880) (v:=16248677800969899066627204430299347399701243984535429882420320653040148190237303308379010736479512471312608152589213455056923924696727200) (by decide +kernel) (by decide +kernel) (by decide +kernel) (combine_totients (a:=11539605262111868145752423648663121414682895881) (b:=7706828965046210211008114900621816537590591609) (u:=11539605262111868145752316226108403553554633990) (v:=7706828965046210211008027112074926603194030212) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime107422554717861128261891 (by decide +kernel) (by decide +kernel)) (square_totient prime87788546889934396561397 (by decide +kernel) (by decide +kernel))) (combine_totients (a:=2882055543749922086187441300741467018886529921) (b:=5637878088854698303974981723485910240591272167064948361453876034720764718536196255484946001) (u:=2882055543749922086187387615962024890952179010) (v:=5637878088854698303974750008184322397660552614936041149952833855244833742755126353719184720) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime53684779442127934350911 (by decide +kernel) (by decide +kernel)) (combine_totients (a:=2634905846093315491769885581997929400598664921) (b:=2139688633358109072607346352882447202891239481) (u:=2634905846093315491769834250663969592818390260) (v:=2139688633358109072607300096113933199353331172) (by decide +kernel) (by decide +kernel) (by decide +kernel) (square_totient prime51331333959807780274661 (by decide +kernel) (by decide +kernel)) (square_totient prime46256768514003537908309 (by decide +kernel) (by decide +kernel))))))))

theorem minima : 10^1019 < divisor12 ∧ 10^1019 < divisor18 ∧ 10^1019 < divisorFive := by
  decide +kernel

theorem totient_minima : 10^1019 < divisor12.totient ∧ 10^1019 < divisor18.totient ∧
    10^1019 < divisorFive.totient := by
  rw [phi12,phi18,phiFive]
  decide +kernel

/-- Every smaller member of an all-even totient pair has one of three fixed divisors. -/
theorem divisors {x y : ℕ} (xp : 0<x) (ord : x≤y) (xe : 2∣x) (ye : 2∣y)
    (same : x.totient=y.totient) (covers : ∀ z:ℕ,z.totient=x.totient→z=x∨z=y) :
    divisor12 ∣ x ∨ divisor18 ∣ x ∨ divisorFive ∣ x := by
  have four := four_both xp (lt_of_lt_of_le xp ord) xe ye same covers
  by_cases classicalSteps : ClassicalReady x
  · by_cases cube : 27 ∣ x
    · exact .inr (.inl (tree18 four.1 classicalSteps cube))
    · exact .inl (tree12 four.1 classicalSteps cube)
  · unfold ClassicalReady at classicalSteps
    push Not at classicalSteps
    obtain ⟨p,hp,residue,rule,missing⟩ := classicalSteps
    have pars := missing_square_ratio xp covers hp rule missing
    have eight := eight_from_odd_index ord four.2 hp (by rintro rfl; exact residue rfl) pars.1 pars.2
    apply Or.inr (Or.inr (treeFive eight ?_))
    intro q hq modq elig
    by_contra missq
    have other := identified_prime xp covers hq elig missq
    have eq : p = q := pars.1.symm.trans other.1
    exact residue (eq ▸ modq)

end PairRange

namespace PairRange

/-- If every member of a finite set of positive integers up to N is a multiple
of one of D given divisors, each at least B, at most |D| floor(N/B) can occur. -/
private theorem count_covered {N B : ℕ} (D S : Finset ℕ) (bpos : 0<B)
    (rangeS : ∀ x∈S, 0<x ∧ x≤N)
    (divisor : ∀ x∈S, ∃ d∈D, d ∣ x)
    (floor : ∀ d∈D, B≤d) : S.card ≤ D.card*(N/B) := by
  let I := Finset.Icc 1 (N/B)
  let mult (d : ℕ) := I.image (d*·)
  have incl : S ⊆ D.biUnion mult := by
    intro x hx
    obtain ⟨d,hd,dvd⟩ := divisor x hx
    obtain ⟨xpos,xle⟩ := rangeS x hx
    obtain ⟨k,hk⟩ := dvd
    have kpos : 0<k := Nat.pos_of_dvd_of_pos (hk ▸ dvd_mul_left _ _) xpos
    have kle : k≤N/B := by
      apply (Nat.le_div_iff_mul_le bpos).mpr
      calc
        k*B ≤ k*d := Nat.mul_le_mul_left _ (floor d hd)
        _ = x := by simpa [mul_comm] using hk.symm
        _ ≤ N := xle
    apply Finset.mem_biUnion.mpr ⟨d,hd,?_⟩
    exact Finset.mem_image.mpr ⟨k,Finset.mem_Icc.mpr ⟨kpos,kle⟩,hk.symm⟩
  calc
    S.card ≤ (D.biUnion mult).card := Finset.card_le_card incl
    _ ≤ ∑ d ∈ D, (mult d).card := Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ D, I.card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _ = D.card*(N/B) := by simp [I]

private theorem count_three {a b c B N : ℕ} (S : Finset ℕ) (bpos : 0 < B)
    (lower : B < a ∧ B < b ∧ B < c) (rangeS : ∀ x ∈ S, 0 < x ∧ x ≤ N)
    (divides : ∀ x ∈ S, a ∣ x ∨ b ∣ x ∨ c ∣ x) :
    S.card ≤ 3*(N/B) := by
  let D : Finset ℕ := {a,b,c}
  have cover (x : ℕ) (hx : x ∈ S) : ∃ d ∈ D, d ∣ x := by
    rcases divides x hx with ha|hb|hc
    · exact ⟨a, Finset.mem_insert_self _ _, ha⟩
    · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hb⟩
    · exact ⟨c, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hc⟩
  have sizes (d : ℕ) (hd : d ∈ D) : B ≤ d := by
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl|rfl|rfl
    · exact lower.1.le
    · exact lower.2.1.le
    · exact lower.2.2.le
  have card : D.card ≤ 3 := calc
    D.card ≤ ({b,c} : Finset ℕ).card+1 := Finset.card_insert_le _ _
    _ ≤ ({c} : Finset ℕ).card+1+1 := Nat.add_le_add_right (Finset.card_insert_le _ _) _
    _ = 3 := by simp
  exact (count_covered D S bpos rangeS cover sizes).trans (Nat.mul_le_mul_right _ card)

/-- The smaller and larger members of a two-element, all-even totient fiber. -/
def EvenPair (x y : ℕ) : Prop :=
  x < y ∧ 2 ∣ x ∧ 2 ∣ y ∧ x.totient=y.totient ∧
  ∀ z : ℕ, z.totient=x.totient → z=x ∨ z=y

private theorem first_positive {x y : ℕ} (h : EvenPair x y) : 0 < x := by
  by_contra! hz
  have : x=0 := by omega
  subst x
  have yz : y=0 := Nat.totient_eq_zero.mp (by simpa using h.2.2.2.1.symm)
  exact (Nat.not_lt_zero _ (yz ▸ h.1))

private theorem divisors_of_pair {x y : ℕ} (pair : EvenPair x y) :
    divisor12 ∣ x ∨ divisor18 ∣ x ∨ divisorFive ∣ x :=
  divisors (first_positive pair) pair.1.le pair.2.1 pair.2.2.1 pair.2.2.2.1 pair.2.2.2.2

private theorem totients_of_pair {x y : ℕ} (pair : EvenPair x y) :
    divisor12.totient ∣ x.totient ∨ divisor18.totient ∣ x.totient ∨ divisorFive.totient ∣ x.totient :=
  (divisors_of_pair pair).imp Nat.totient_dvd_of_dvd
    (fun h => h.imp Nat.totient_dvd_of_dvd Nat.totient_dvd_of_dvd)

private theorem large_of_divisors {a b c v B : ℕ} (vp : 0<v) (lo : B<a ∧ B<b ∧ B<c)
    (cover : a ∣ v ∨ b ∣ v ∨ c ∣ v) : B<v := by
  rcases cover with ha|hb|hc
  · exact lo.1.trans_le (Nat.le_of_dvd vp ha)
  · exact lo.2.1.trans_le (Nat.le_of_dvd vp hb)
  · exact lo.2.2.trans_le (Nat.le_of_dvd vp hc)

theorem large_even_pair {x y : ℕ} (pair : EvenPair x y) :
    10^1019 < x ∧ 10^1019 < x.totient :=
  ⟨large_of_divisors (first_positive pair) minima (divisors_of_pair pair),
    large_of_divisors (Nat.totient_pos.mpr (first_positive pair)) totient_minima (totients_of_pair pair)⟩

/-- When the smaller member or the common totient is at most ten raised to the
power 1019, the two preimages are an odd number and twice that number. -/
theorem doubling_below_bound {n m : ℕ} (distinct : n ≠ m) (same : n.totient=m.totient)
    (covers : ∀ z : ℕ, z.totient=n.totient → z=n ∨ z=m)
    (small : min n m ≤ 10^1019 ∨ n.totient ≤ 10^1019) :
    (Odd n ∧ m=2*n) ∨ (Odd m ∧ n=2*m) := by
  by_cases on : Odd n
  · rcases covers (2*n) (Nat.totient_two_mul_of_odd on) with h|h
    · obtain ⟨k,hk⟩ := on; omega
    · exact Or.inl ⟨on,h.symm⟩
  by_cases om : Odd m
  · rcases covers (2*m) ((Nat.totient_two_mul_of_odd om).trans same.symm) with h|h
    · exact Or.inr ⟨om,h.symm⟩
    · obtain ⟨k,hk⟩ := om; omega
  have nx := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp on)
  have my := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp om)
  rcases lt_or_gt_of_ne distinct with lt|gt
  · have pair : EvenPair n m := ⟨lt,nx,my,same,covers⟩
    have big := large_even_pair pair
    rw [min_eq_left lt.le] at small
    exact False.elim (small.elim (Nat.not_le_of_gt big.1) (Nat.not_le_of_gt big.2))
  · have pair : EvenPair m n := ⟨gt,my,nx,same.symm,fun z h => (covers z (h.trans same.symm)).symm⟩
    have big := large_even_pair pair
    rw [min_eq_right gt.le,same] at small
    exact False.elim (small.elim (Nat.not_le_of_gt big.1) (Nat.not_le_of_gt big.2))

open scoped Classical in
/-- Counts distinct smaller preimages of all-even two-element fibers. -/
theorem smaller_count (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun x => ∃ y, EvenPair x y)).card ≤ 3*(N/10^1019) := by
  apply count_three _ (by positivity) minima
  · exact fun _ h => Finset.mem_Icc.mp (Finset.mem_filter.mp h).1
  · intro x h
    obtain ⟨y,pair⟩ := (Finset.mem_filter.mp h).2
    exact divisors_of_pair pair

open scoped Classical in
/-- Counts distinct totient values with exactly two preimages, both even. -/
theorem totient_value_count (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun v => ∃ x y, EvenPair x y ∧ x.totient=v)).card ≤
      3*(N/10^1019) := by
  apply count_three _ (by positivity) totient_minima
  · exact fun _ h => Finset.mem_Icc.mp (Finset.mem_filter.mp h).1
  · intro v h
    obtain ⟨x,y,pair,rfl⟩ := (Finset.mem_filter.mp h).2
    exact totients_of_pair pair

end PairRange

namespace PairRange

open scoped Classical in
/-- Counts both members of every all-even two-element fiber, including a
smaller member whose partner exceeds N. -/
theorem member_count (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun x => ∃ y, EvenPair x y ∨ EvenPair y x)).card ≤
      6*(N/10^1019) := by
  let S := (Finset.Icc 1 N).filter (fun x => ∃ y, EvenPair x y ∨ EvenPair y x)
  let V := (Finset.Icc 1 N).filter (fun v => ∃ x y, EvenPair x y ∧ x.totient=v)
  have maps : Set.MapsTo Nat.totient (S : Set ℕ) (V : Set ℕ) := by
    intro x hx
    obtain ⟨range, y, pair⟩ := Finset.mem_filter.mp hx
    obtain ⟨positive, le⟩ := Finset.mem_Icc.mp range
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨Nat.totient_pos.mpr positive,(Nat.totient_le x).trans le⟩,?_⟩
    rcases pair with forward|backward
    · exact ⟨x,y,forward,rfl⟩
    · exact ⟨y,x,backward,backward.2.2.2.1⟩
  have each (v : ℕ) (hv : v ∈ V) : ((S.filter (fun x => x.totient = v)).card) ≤ 2 := by
    obtain ⟨a,b,pair,rfl⟩ := (Finset.mem_filter.mp hv).2
    have sub : S.filter (fun x => x.totient = a.totient) ⊆ {a,b} := by
      intro x hx
      simpa only [Finset.mem_insert,Finset.mem_singleton] using
        pair.2.2.2.2 x (Finset.mem_filter.mp hx).2
    calc
      _ ≤ ({a,b} : Finset ℕ).card := Finset.card_le_card sub
      _ ≤ ({b} : Finset ℕ).card+1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  calc
    S.card = ∑ v ∈ V, (S.filter (fun x => x.totient = v)).card :=
      Finset.card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _v ∈ V, 2 := Finset.sum_le_sum each
    _ = V.card*2 := by simp
    _ ≤ (3*(N/10^1019))*2 := Nat.mul_le_mul_right _ (totient_value_count N)
    _ = 6*(N/10^1019) := by ring

end PairRange

#print axioms TotientDefect.neighboring_pair
#print axioms TotientDefect.missing_square_ratio
#print axioms TotientDefect.three_rules_on_both_sides
#print axioms TotientDefect.twelve_prime_dvd
#print axioms TotientDefect.four_both
#print axioms TotientDefect.eight_from_odd_index
#print axioms PairRange.divisors
#print axioms PairRange.minima
#print axioms PairRange.totient_minima
#print axioms PairRange.doubling_below_bound
#print axioms PairRange.smaller_count
#print axioms PairRange.totient_value_count
#print axioms PairRange.member_count
