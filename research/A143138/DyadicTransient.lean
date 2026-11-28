import research.A143138.DyadicPeriods
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic

/-!
# The exact transient of A143138 modulo powers of two and three times powers of two

All positive eventual periods begin at max(2,e) for modulus 2^e where e>0,
or 3·2^e where e≥0. Every single positive row before that index fails.
-/

namespace BalaDyadic

theorem factorial_twos_lt {j : ℕ} (jp : 0<j) : j.factorial.factorization 2 < j := by
  have legendre := Nat.sub_one_mul_factorization_factorial (n:=j) Nat.prime_two
  have digit := Nat.getLast_digit_ne_zero 2 jp.ne'
  have le := List.le_sum_of_mem (List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero.mpr jp.ne' : (Nat.digits 2 j) ≠ []))
  norm_num at legendre
  omega

private theorem odd_factorial_twos {j : ℕ} (hj : 2≤j) (odd : ¬2∣j) :
    j.factorial.factorization 2 ≤ j-2 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
  have small := factorial_twos_lt (show 0 < i by omega)
  have zero := Nat.factorization_eq_zero_of_not_dvd odd
  rw [Nat.factorial_succ,Nat.factorization_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _)]
  simp only [Finsupp.coe_add,Pi.add_apply,zero,zero_add]
  omega

private theorem even_binomial {j u : ℕ} (jpos : 0<j) (ej : 2∣j) (uo : ¬2∣u) :
    2 ∣ (2*j).choose (2*u) := by
  have upos : 0<u := by by_contra! h; simp [show u=0 by omega] at uo
  have bin := Nat.add_one_mul_choose_eq (2*j-1) (2*u-1)
  rw [show 2*j-1+1=2*j by omega,show 2*u-1+1=2*u by omega] at bin
  have eq : j * (2*j-1).choose (2*u-1) = (2*j).choose (2*u)*u := by nlinarith only [bin]
  have both : 2 ∣ (2*j).choose (2*u)*u := eq ▸ (dvd_mul_of_dvd_left ej _)
  exact (Nat.prime_two.dvd_mul.mp both).resolve_right uo

/-- All even bases in columns j≥2 vanish one 2-adic digit beyond row n,
including the 2-part of the denominator j!. -/
theorem even_numerator_dvd {j n l : ℕ} (hj : 2≤j) (hn : 2≤n) (hl : 2∣l) :
    2^(n+1+j.factorial.factorization 2) ∣ (2*j).choose l * l^(n-1+j) := by
  let r := n-1+j
  have power : 2^r ∣ l^r := pow_dvd_pow_of_dvd hl r
  have jp : 0<j := by omega
  by_cases ej : 2∣j
  · have cap := factorial_twos_lt jp
    have le : n+1+j.factorial.factorization 2 ≤ r+1 := by dsimp [r]; omega
    apply (pow_dvd_pow 2 le).trans
    obtain ⟨u,rfl⟩ := hl
    by_cases eu : 2∣u
    · have four : 2^2 ∣ 2*u := Nat.mul_dvd_mul (dvd_refl 2) eu
      have more := pow_dvd_pow_of_dvd four r
      rw [←pow_mul] at more
      have rl : r+1 ≤ 2*r := by dsimp [r]; omega
      exact dvd_mul_of_dvd_right ((pow_dvd_pow 2 rl).trans more) _
    · rw [pow_succ',Nat.mul_comm 2 (2^r)]
      simpa only [Nat.mul_comm] using Nat.mul_dvd_mul power (even_binomial jp ej eu)
  · have le : n+1+j.factorial.factorization 2 ≤ r := by
      have bound := odd_factorial_twos hj ej
      dsimp [r]; omega
    exact dvd_mul_of_dvd_right ((pow_dvd_pow 2 le).trans power) _

end BalaDyadic

namespace BalaTransient

open Finset

/-- Alternating binomial expression for the k-th Stirling column. -/
def spectrum (k n : ℕ) : ℤ :=
  ∑ i ∈ range (k+1), (k.choose i : ℤ) * (-1:ℤ)^i * (i:ℤ)^n

private theorem spectrum_start (k : ℕ) : spectrum (k+1) 0 = 0 := by
  have h := add_pow (-1:ℤ) 1 (k+1)
  simpa [spectrum,mul_comm] using h.symm

private theorem spectrum_step (k n : ℕ) :
    spectrum (k+1) (n+1) = (k+1:ℤ)*(spectrum (k+1) n - spectrum k n) := by
  have ext : spectrum k n =
      ∑ i ∈ range (k+1+1), (k.choose i : ℤ)*(-1:ℤ)^i*(i:ℤ)^n := by
    simp [spectrum,sum_range_succ]
  rw [ext]
  unfold spectrum
  rw [←sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' : i≤k+1 := by simpa using mem_range.mp hi
  have id : (k.choose i:ℤ)*(k+1) = ((k+1).choose i:ℤ)*((k+1:ℤ)-i) := by
    exact_mod_cast Nat.choose_mul_succ_eq (n:=k) (k:=i) |>.trans (rfl)
  rw [pow_succ]
  linear_combination ((-1:ℤ)^i * (i:ℤ)^n)*id

theorem stirling_spectrum (n k : ℕ) :
    spectrum k n = (-1:ℤ)^k*(k.factorial:ℤ)*Nat.stirlingSecond n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [spectrum]
    | succ k => simp [spectrum_start]
  | succ n ih =>
    cases k with
    | zero => simp [spectrum]
    | succ k =>
      rw [spectrum_step,ih,ih,Nat.stirlingSecond_succ_succ,Nat.factorial_succ]
      push_cast
      rw [pow_succ]
      ring

/-- The sign in the spectral formula is positive at the even column indices used in A143138. -/
theorem weight_spectrum (j r : ℕ) :
    (j.factorial:ℤ)*((BalaResidues.weight j:ℤ)*(Nat.stirlingSecond r (2*j):ℤ)) =
    spectrum (2*j) r := by
  have d := Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega : j≤2*j))
  have p : ((BalaResidues.weight j:ℤ)*(j.factorial:ℤ))=((2*j).factorial:ℤ) := by
    exact_mod_cast d
  rw [stirling_spectrum,show (-1:ℤ)^(2*j)=1 by rw [pow_mul]; norm_num]
  rw [one_mul,←p]
  ring

end BalaTransient

namespace BalaTransient

open Finset

def col (n j : ℕ) : ℕ :=
  BalaResidues.weight j * Nat.stirlingSecond (n-1+j) (2*j)

private theorem cancel_factorial {j e x y : ℕ}
    (cong : j.factorial*x ≡ j.factorial*y [MOD 2^(e+j.factorial.factorization 2)]) :
    x ≡ y [MOD 2^e] := by
  let d := j.factorial.factorization 2
  let u := j.factorial / 2^d
  have split : 2^d*u=j.factorial := Nat.ordProj_mul_ordCompl_eq_self _ _
  have cop : Nat.Coprime 2 u := Nat.coprime_ordCompl Nat.prime_two (Nat.factorial_ne_zero _)
  have tmp : 2^d*(u*x) ≡ 2^d*(u*y) [MOD 2^d*2^e] := by
    rw [←pow_add,Nat.add_comm d e,←Nat.mul_assoc,←Nat.mul_assoc,split]
    exact cong
  exact Nat.ModEq.cancel_left_of_coprime (cop.pow_left e) (Nat.ModEq.mul_left_cancel' (by positivity : 2^d≠0) tmp)

/-- A single common multiple of the Euler period simultaneously returns every
column from index two onward, including the row immediately before the stable tail. -/
theorem column_return {e K n j : ℕ} (hj : 2≤j) (hn : 2≤n) (he : e≤n+1) :
    col (n+(2^(2*e)).totient*K) j ≡ col n j [MOD 2^e] := by
  let P := (2^(2*e)).totient*K
  by_cases large : e≤j
  · have kill := (pow_dvd_pow 2 large).trans (BalaResidues.two_pow_dvd_weight j)
    have zero (r : ℕ) : col r j ≡ 0 [MOD 2^e] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left kill _)
    exact (zero _).trans (zero _).symm
  let d := j.factorial.factorization 2
  have sd : e+d ≤ 2*e := by
    have vd := BalaDyadic.factorial_twos_lt (by omega : 0<j)
    dsimp [d]; omega
  have spectra : spectrum (2*j) (n+P-1+j) ≡ spectrum (2*j) (n-1+j) [ZMOD (2:ℤ)^(e+d)] := by
    apply Int.ModEq.sum
    intro i _
    have num : (2*j).choose i * i^(n+P-1+j) ≡ (2*j).choose i * i^(n-1+j) [MOD 2^(e+d)] := by
      by_cases even : 2∣i
      · have kill (r : ℕ) (hr : 2≤r) (hr' : e≤r+1) :
            (2*j).choose i * i^(r-1+j) ≡ 0 [MOD 2^(e+d)] :=
          Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow 2 (by dsimp [d]; omega :
            e+d≤r+1+j.factorial.factorization 2)).trans
            (BalaDyadic.even_numerator_dvd hj hr even))
        exact (kill _ (by omega) (by omega)).trans (kill _ hn he).symm
      · have cop := (Nat.prime_two.coprime_iff_not_dvd.mpr even).symm.pow_right (2*e)
        have powp := ((Nat.ModEq.pow_totient cop).pow K).of_dvd (pow_dvd_pow 2 sd)
        have ret : i^P ≡ 1 [MOD 2^(e+d)] := by simpa [P,pow_mul] using powp
        rw [show n+P-1+j = n-1+j+P by omega,pow_add i (n-1+j) P]
        exact (by simpa using (ret.mul_left (i^(n-1+j))).mul_left ((2*j).choose i))
    have zz := Int.natCast_modEq_iff.mpr num
    push_cast at zz
    simpa only [mul_right_comm _ ((-1:ℤ)^i)] using zz.mul_right ((-1:ℤ)^i)
  rw [←weight_spectrum,←weight_spectrum] at spectra
  apply cancel_factorial (j:=j)
  apply Int.natCast_modEq_iff.mp
  push_cast
  exact spectra

end BalaTransient

namespace BalaTransient

open Finset
local notation "s" => OMA.S_oeis_a143138.sequence

private theorem first_two {n : ℕ} (hn : 2≤n) :
    ((∑ j ∈ range 2, col n j : ℕ):ℤ) = (2:ℤ)^n-2 := by
  have h := weight_spectrum 1 n
  norm_num [spectrum,sum_range_succ,Nat.choose,zero_pow (by omega : n≠0)] at h
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n-1≠0)
  have hz : Nat.stirlingSecond (n-1) 0 = 0 := hk ▸ Nat.stirlingSecond_succ_zero k
  simp only [sum_range_succ,sum_range_zero,zero_add,col,Nat.mul_zero,Nat.add_zero,hz,
    Nat.mul_one,show n-1+1=n by omega]
  push_cast
  linarith

private theorem adjusted_sum {n J : ℕ} (hn : 2≤n) (hJ : n≤J) :
    (s n:ℤ)-(2:ℤ)^n = (↑(∑ j ∈ Ico 2 J,col n j):ℤ)-2 := by
  have zero : ∑ j ∈ Ico n J,col n j = 0 := by
    apply sum_eq_zero
    intro j hj
    have ge := (mem_Ico.mp hj).1
    simp [col,Nat.stirlingSecond_eq_zero_of_lt (by omega : n-1+j<2*j)]
  have pad := sum_Ico_consecutive (col n) hn hJ
  rw [zero,add_zero] at pad
  have row : s n = (∑ j∈range 2, col n j) + ∑ j∈Ico 2 J,col n j := by
    change (∑ j∈range n,col n j) = _
    rw [←pad,sum_range_add_sum_Ico _ hn]
  rw [row]
  push_cast
  have a := first_two hn
  push_cast at a
  linarith

/-- For an arbitrarily large common shift, a(n)−2^n already repeats at the
last possible exceptional row, one row before the stable tail modulo 2^e. -/
theorem large_return (e K : ℕ) : ∃ P : ℕ, K≤P ∧ ∀ n : ℕ, 2≤n → e≤n+1 →
    (s (n+P):ℤ) - (2:ℤ)^(n+P) ≡ (s n:ℤ) - (2:ℤ)^n [ZMOD (2:ℤ)^e] := by
  let P := (2^(2*e)).totient*K
  have pos := Nat.totient_pos.mpr (pow_pos (by decide : 0<2) (2*e))
  refine ⟨P,by dsimp [P]; nlinarith,?_⟩
  intro n hn he
  have ret : (∑ j ∈ Ico 2 (n+P),col (n+P) j) ≡ ∑ j ∈ Ico 2 (n+P),col n j [MOD 2^e] := by
    apply Nat.ModEq.sum
    intro j hj
    exact column_return (mem_Ico.mp hj).1 hn he
  have rz := Int.natCast_modEq_iff.mpr ret
  rw [adjusted_sum (by omega : 2≤n+P) (Nat.le_refl (n+P)),adjusted_sum hn (Nat.le_add_right n P)]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using rz.sub (Int.ModEq.refl 2)

end BalaTransient

namespace BalaTransient

private abbrev s := OMA.S_oeis_a143138.sequence
private abbrev adjusted (n : ℕ) : ℤ := (s n : ℤ) - (2:ℤ)^n

private theorem cast_eq {e x y : ℕ} :
    (x:ℤ) ≡ (y:ℤ) [ZMOD (2:ℤ)^e] ↔ x ≡ y [MOD 2^e] := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using (Int.natCast_modEq_iff (a:=x) (b:=y) (n:=2^e))

private theorem vanishes {e n : ℕ} (hn : e≤n) : (2:ℤ)^n ≡ 0 [ZMOD (2:ℤ)^e] :=
  Int.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ hn)

private theorem adjust_tail {e n : ℕ} (hn : e≤n) : adjusted n ≡ (s n:ℤ) [ZMOD (2:ℤ)^e] := by
  simpa only [adjusted,sub_zero] using (Int.ModEq.refl (s n:ℤ)).sub (vanishes hn)

private theorem adjusted_shift {e t n : ℕ}
    (period : BalaResidues.PeriodMod (2^e) t) (hn : 2≤n) (near : e≤n+1) :
    adjusted (n+t) ≡ adjusted n [ZMOD (2:ℤ)^e] := by
  obtain ⟨N,tail⟩ := period
  obtain ⟨P,hP,ret⟩ := large_return e (max N e)
  have Nle := (Nat.le_max_left N e).trans hP
  have ele := (Nat.le_max_right N e).trans hP
  have left : adjusted (n+t) ≡ adjusted (n+t+P) [ZMOD (2:ℤ)^e] :=
    (ret (n+t) (by omega) (by omega)).symm
  have high := cast_eq.mpr (tail (n+P) (by omega))
  rw [show n+P+t=n+t+P by omega] at high
  exact left.trans ((adjust_tail (n:=n+t+P) (by omega)).trans
    (high.trans ((adjust_tail (n:=n+P) (by omega)).symm.trans (ret n hn near))))

private theorem even_rows {n : ℕ} (hn : 2≤n) : s n ≡ 0 [MOD 2] := by
  by_cases eq : n=2
  · subst n; decide +kernel
  · have trim := Nat.mod_mod_of_dvd (s n) (by decide : 2∣24)
    rw [BalaResidues.mod24_pattern (by omega)] at trim
    change s n%2=0
    split_ifs at trim <;> omega

private theorem fails_one {e t : ℕ} (he : 0<e) (ht : 0<t) :
    ¬s (1+t) ≡ s 1 [MOD 2^e] := by
  intro eq
  have h := (even_rows (n:=1+t) (by omega)).symm.trans (eq.of_dvd (dvd_pow_self 2 he.ne'))
  exact (by decide +kernel : ¬0 ≡ s 1 [MOD 2]) h

private theorem fails_at_last {e t n : ℕ}
    (ht : 0<t) (hn : 2≤n) (last : e=n+1) (period : BalaResidues.PeriodMod (2^e) t) :
    ¬s (n+t) ≡ s n [MOD 2^e] := by
  intro eq
  have b := adjusted_shift period hn (by omega)
  have shift := (cast_eq.mpr eq).sub b
  change (s (n+t):ℤ)-((s (n+t):ℤ)-(2:ℤ)^(n+t)) ≡
    (s n:ℤ)-((s n:ℤ)-(2:ℤ)^n) [ZMOD (2:ℤ)^e] at shift
  simp only [sub_sub_cancel] at shift
  have zero := shift.symm.trans (vanishes (show e≤n+t by omega))
  have div : 2^e ∣ (2:ℕ)^n := by exact_mod_cast Int.modEq_zero_iff_dvd.mp zero
  have le := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp div
  omega

/-- Any positive eventual period modulo a positive power of two first works
at row max(2,e). -/
theorem shift_onset {e t N : ℕ}
    (he : 0<e) (ht : 0<t) (period : BalaResidues.PeriodMod (2^e) t) :
    (∀ n≥N, s (n+t) ≡ s n [MOD 2^e]) ↔ max 2 e ≤ N := by
  constructor
  · intro all
    have two : 2≤N := by
      by_contra! small
      exact fails_one he ht (all 1 (by omega))
    apply Nat.max_le.mpr ⟨two,?_⟩
    by_contra! small
    have eq := all (e-1) (by omega)
    exact fails_at_last ht (n:=e-1) (by omega) (by omega) period eq
  · intro bound n hn
    have two := (Nat.le_max_left 2 e).trans (bound.trans hn)
    have ep := (Nat.le_max_right 2 e).trans (bound.trans hn)
    exact cast_eq.mp ((adjust_tail (n:=n+t) (by omega)).symm.trans
      ((adjusted_shift period two (by omega)).trans (adjust_tail ep)))

theorem least_shift_onset {e N : ℕ} (he : 0<e) :
    (∀ n≥N, s (n+2^(e-2)) ≡ s n [MOD 2^e]) ↔ max 2 e ≤ N :=
  shift_onset he (pow_pos (by decide) _) (BalaResidues.least_dyadic_period e).1.2

private theorem mod3_from_two {n : ℕ} (hn : 2≤n) :
    s n % 3 = if n%2=0 then 2 else 0 := by
  by_cases h : n=2
  · subst n; decide +kernel
  · have trim := Nat.mod_mod_of_dvd (s n) (by decide : 3∣24)
    rw [BalaResidues.mod24_pattern (by omega)] at trim
    split_ifs at * <;> omega

/-- The same starting index works exactly for any positive eventual shift
also constrained modulo three. This includes e=0, i.e. modulus three. -/
theorem mixed_shift_onset {e t N : ℕ} (ht : 0<t)
    (period : BalaResidues.PeriodMod (3*2^e) t) :
    (∀ n≥N, s (n+t) ≡ s n [MOD 3*2^e]) ↔ max 2 e ≤ N := by
  have dyadic : BalaResidues.PeriodMod (2^e) t := by
    obtain ⟨M,hm⟩ := period
    exact ⟨M,fun n hn => (hm n hn).of_dvd (dvd_mul_left _ _)⟩
  have even := (Nat.dvd_lcm_left 2 (2^(e-2))).trans ((BalaResidues.mixed_periods e t).mp period)
  constructor
  · intro all
    by_cases he : 0<e
    · exact (shift_onset he ht dyadic).mp
        (fun n hn => (all n hn).of_dvd (dvd_mul_left _ _))
    · have z : e=0 := by omega
      subst e
      simp only [Nat.max_zero]
      by_contra! small
      have eq := (all 1 (by omega)).of_dvd (dvd_mul_right 3 (2^0))
      change s (1+t)%3 = s 1%3 at eq
      rw [mod3_from_two (by omega),if_neg (by omega),show s 1%3=1 by decide +kernel] at eq
      contradiction
  · intro bound n hn
    have two := (Nat.le_max_left 2 e).trans (bound.trans hn)
    apply (Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 3 2).pow_right e)).mp
    constructor
    · change s (n+t)%3=s n%3
      rw [mod3_from_two (by omega),mod3_from_two two]
      split_ifs <;> omega
    · by_cases he : 0<e
      · exact (shift_onset he ht dyadic).mpr bound n hn
      · rw [show e=0 by omega,pow_zero]; exact Nat.modEq_one

theorem least_mixed_shift_onset (e N : ℕ) :
    (∀ n≥N, s (n+Nat.lcm 2 (2^(e-2))) ≡ s n [MOD 3*2^e]) ↔ max 2 e ≤ N :=
  mixed_shift_onset (BalaResidues.least_mixed_period e).1.1
    (BalaResidues.least_mixed_period e).1.2

/-- Each individual positive row strictly before the onset fails, for any
positive eventual period at this modulus. -/
theorem shift_at_iff {e t n : ℕ}
    (he : 0<e) (ht : 0<t) (hn : 0<n) (period : BalaResidues.PeriodMod (2^e) t) :
    s (n+t) ≡ s n [MOD 2^e] ↔ max 2 e ≤ n := by
  constructor
  · intro eq
    have two : 2≤n := by
      by_contra! small
      exact fails_one he ht (show s (1+t) ≡ s 1 [MOD 2^e] by simpa [show n=1 by omega] using eq)
    apply Nat.max_le.mpr ⟨two,?_⟩
    by_contra! early
    have d : 2^(n+1)∣(2:ℕ)^e := pow_dvd_pow 2 (by omega)
    obtain ⟨M,tail⟩ := period
    have shorter : BalaResidues.PeriodMod (2^(n+1)) t :=
      ⟨M,fun k hk => (tail k hk).of_dvd d⟩
    exact fails_at_last ht two rfl shorter (eq.of_dvd d)
  · intro past
    exact (shift_onset he ht period).mpr past n le_rfl

theorem mixed_shift_at_iff {e t n : ℕ}
    (ht : 0<t) (hn : 0<n) (period : BalaResidues.PeriodMod (3*2^e) t) :
    s (n+t) ≡ s n [MOD 3*2^e] ↔ max 2 e ≤ n := by
  constructor
  · intro eq
    by_cases he : 0<e
    · obtain ⟨M,tail⟩ := period
      have dyadic : BalaResidues.PeriodMod (2^e) t :=
        ⟨M,fun k hk => (tail k hk).of_dvd (dvd_mul_left _ _)⟩
      exact (shift_at_iff he ht hn dyadic).mp (eq.of_dvd (dvd_mul_left _ _))
    · have z : e=0 := by omega
      subst e
      simp only [Nat.max_zero]
      by_contra! small
      have even := (Nat.dvd_lcm_left 2 (2^(0-2))).trans ((BalaResidues.mixed_periods 0 t).mp period)
      have atOne := eq.of_dvd (dvd_mul_right 3 (2^0))
      change s (n+t)%3 = s n%3 at atOne
      rw [show n=1 by omega,mod3_from_two (by omega),if_neg (by omega),
        show s 1%3=1 by decide +kernel] at atOne
      contradiction
  · intro past
    exact (mixed_shift_onset ht period).mpr past n le_rfl

end BalaTransient
