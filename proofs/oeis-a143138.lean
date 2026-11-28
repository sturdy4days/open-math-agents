import OMAStatements.S_oeis_a143138
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Matrix.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.ModEq

/-!
# Euler's totient is an eventual period of A143138

Peter Bala proposed this conjecture on February 18, 2026. In the shifted
Stirling formula for A143138 the j-th coefficient is the factorial ratio
(2j)!/j!. It is divisible by every positive integer at most 2j.

For a prime p with m < p^(b+1), the Stirling transition matrix through
column m satisfies U^(p^(b+1)) = U^(p^b) modulo p. Its characteristic
polynomial divides (X^p-X)^(p^b). A commuting-power lifting argument gives
the corresponding equality modulo p^(t+1) after multiplying both exponents
by p^t. The factorial ratio then absorbs p^b for m=2j. For each prime
power only finitely many weighted columns survive. The Chinese remainder
argument combines the resulting periods.

Kwong studied the minimum periods of fixed Stirling columns modulo arbitrary
integers. Danesh used suppression by weights to prove two other conjectures
of Bala about unshifted Stirling transforms. Here the shifts in the first
Stirling index vary with the column, and the proof applies to the exact
factorial-ratio formula in the registered A143138 statement.

* Peter Bala, OEIS A143138, https://oeis.org/A143138
* Y. H. Harris Kwong, “Minimum periods of S(n,k) modulo M,”
  The Fibonacci Quarterly 27 (1989), https://www.fq.math.ca/Scanned/27-3/kwong.pdf
* Payam Danesh, “Eventual periodicity of weighted Stirling transforms and
  two conjectures of Bala” (2026), https://doi.org/10.33774/coe-2026-4d6jr
-/

namespace BalaStirling

/-- Every positive integer through 2j divides the product (j+1)⋯(2j). -/
theorem dvd_factorial_ratio {m j : ℕ} (hm : 0<m) (le : m≤2*j) :
    m ∣ (2*j).factorial / j.factorial := by
  have fact := Nat.factorial_dvd_factorial (show j≤2*j by omega)
  apply (Nat.dvd_div_iff_mul_dvd fact).mpr
  rw [Nat.mul_comm j.factorial m]
  by_cases small : m≤j
  · have twice : j.factorial*j.factorial ∣ (2*j).factorial := by
      simpa [two_mul] using Nat.factorial_mul_factorial_dvd_factorial_add j j
    exact (mul_dvd_mul_right (Nat.dvd_factorial hm small) j.factorial).trans twice
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have ji : j ≤ i := by omega
    have mid := Nat.mul_dvd_mul_left (i+1) (Nat.factorial_dvd_factorial ji)
    rw [←Nat.factorial_succ] at mid
    exact mid.trans (Nat.factorial_dvd_factorial le)

theorem factorial_ratio_tail {k j : ℕ} (pos : 0<k) (h : k≤j) :
    k ∣ (2*j).factorial / j.factorial := dvd_factorial_ratio pos (by omega)

end BalaStirling

namespace BalaStirling

/-- An eventual period can be multiplied without changing its starting index. -/
theorem eventually_period_multiple {f : ℕ → ℕ} {k t N : ℕ}
    (base : ∀ n≥N, f (n+t) ≡ f n [MOD k]) (s : ℕ) :
    ∀ n≥N, f (n+t*s) ≡ f n [MOD k] := by
  induction s with
  | zero => intro n _; simp only [Nat.mul_zero,Nat.add_zero]; rfl
  | succ s ih =>
    intro n hn
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact (base _ (by omega)).trans (ih n hn)

/-- Congruences with Euler's period on each positive prime power imply
the same eventual assertion for every positive modulus. -/
theorem totient_period_from_prime_powers (f : ℕ → ℕ)
    (localPeriod : ∀ p a : ℕ, p.Prime → 0<a →
      ∃ N : ℕ, ∀ n≥N, f (n+(p^a).totient) ≡ f n [MOD p^a]) :
    ∀ k : ℕ, 0<k → ∃ N : ℕ, ∀ n≥N, f (n+k.totient) ≡ f n [MOD k] := by
  apply Nat.recOnPosPrimePosCoprime
  · exact fun p a hp ha _ => localPeriod p a hp ha
  · omega
  · intro _; exact ⟨0,fun _ _ => Nat.modEq_one⟩
  · intro a b ha hb cop ia ib _
    obtain ⟨A,hA⟩ := ia (by omega)
    obtain ⟨B,hB⟩ := ib (by omega)
    obtain ⟨u,hu⟩ := Nat.totient_dvd_of_dvd (dvd_mul_right a b)
    obtain ⟨v,hv⟩ := Nat.totient_dvd_of_dvd (dvd_mul_left b a)
    refine ⟨max A B,fun n hn => (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨?_,?_⟩⟩
    · rw [hu]; exact eventually_period_multiple hA u n (by omega)
    · rw [hv]; exact eventually_period_multiple hB v n (by omega)

end BalaStirling

namespace StirlingPeriod

/-- The upper-bidiagonal transition matrix for the first d+1 Stirling columns. -/
def U (d : ℕ) (R : Type*) [Semiring R] : Matrix (Fin (d+1)) (Fin (d+1)) R :=
  Matrix.of fun i j => if i = j then (j.val : R) else if i.val + 1 = j.val then 1 else 0

end StirlingPeriod

namespace StirlingPeriod
open Finset Polynomial

private noncomputable abbrev factor (p i : ℕ) : (ZMod p)[X] := X - C (i : ZMod p)

private theorem base_product (p : ℕ) [Fact p.Prime] :
    (∏ i ∈ range p, factor p i) ∣ (X^p - X : (ZMod p)[X]) := by
  classical
  have roots : (X^p-X : (ZMod p)[X]).roots = univ.val := by
    simpa only [ZMod.card] using (FiniteField.roots_X_pow_card_sub_X (ZMod p))
  have h := (X^p-X : (ZMod p)[X]).prod_multiset_X_sub_C_dvd
  rw [roots] at h
  change (∏ z : ZMod p, (X - C z)) ∣ _ at h
  let e : Fin p ≃ ZMod p :=
    { toFun := fun i => i.val
      invFun := fun z => ⟨z.val, ZMod.val_lt z⟩
      left_inv := fun i => Fin.ext (by simp [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt])
      right_inv := fun z => by simp }
  rw [← Fin.prod_univ_eq_prod_range]
  have eq := e.prod_comp (fun z : ZMod p => X - C z)
  change (∏ i : Fin p, (X - C (e i))) ∣ _
  rw [eq]
  exact h

private theorem period_product (p k : ℕ) [Fact p.Prime] :
    (∏ i ∈ range (k*p), factor p i) = (∏ i ∈ range p, factor p i)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,prod_range_add,ih,pow_succ]
    congr 1
    apply prod_congr rfl
    intro i hi
    simp [factor,Nat.cast_add,Nat.cast_mul]

private theorem upper (m : ℕ) (R : Type*) [Semiring R] : (U m R).IsUpperTriangular := by
  intro i j hij
  change j.val < i.val at hij
  have ne : i ≠ j := fun h => (Nat.ne_of_gt hij) (Fin.val_eq_of_eq h)
  have next : i.val+1 ≠ j.val := by omega
  simp [U, ne, next]

/-- The lower powers of the Stirling transition become equal modulo p at
the ends of consecutive Frobenius powers once the first block covers the columns. -/
theorem block_power (p m b : ℕ) (hp : p.Prime) (hm : m < p^(b+1)) :
    (U m (ZMod p))^(p^(b+1)) = (U m (ZMod p))^(p^b) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  have characteristic : (U m (ZMod p)).charpoly = ∏ i ∈ range (m+1), factor p i := by
    rw [Matrix.charpoly_of_isUpperTriangular _ (upper _ _), ← Fin.prod_univ_eq_prod_range]
    congr 1
    ext i
    simp [U,factor]
  have partialProd : (∏ i ∈ range (m+1), factor p i) ∣ ∏ i ∈ range (p^(b+1)), factor p i := by
    exact ⟨_, (prod_range_mul_prod_Ico (factor p) hm).symm⟩
  have total : (∏ i ∈ range (p^(b+1)), factor p i) ∣ (X^p-X : (ZMod p)[X])^(p^b) := by
    rw [pow_succ p b, period_product]
    exact pow_dvd_pow_of_dvd (base_product p) _
  have target : (X^p-X : (ZMod p)[X])^(p^b) = X^(p^(b+1))-X^(p^b) := by
    rw [sub_pow_char_pow,←pow_mul,pow_succ']
  rw [target] at total
  rw [←characteristic] at partialProd
  obtain ⟨Q,eq⟩ := partialProd.trans total
  have ann := congrArg (aeval (U m (ZMod p))) eq
  simpa only [map_mul,map_sub,map_pow,aeval_X,Matrix.aeval_self_charpoly,zero_mul,sub_eq_zero] using ann

end StirlingPeriod

namespace StirlingPeriod

open Finset

abbrev IntegralMatrix (d : ℕ) := Matrix (Fin (d+1)) (Fin (d+1)) ℤ

def reduceMatrix {d : ℕ} (k : ℕ) :
    IntegralMatrix d →+* Matrix (Fin (d+1)) (Fin (d+1)) (ZMod k) :=
  (Int.castRingHom (ZMod k)).mapMatrix

theorem reduction_zero {d : ℕ} (k : ℕ) (M : IntegralMatrix d) :
    reduceMatrix k M = 0 ↔ (k : IntegralMatrix d) ∣ M := by
  constructor
  · intro h
    have each (i j : Fin (d+1)) : (k : ℤ) ∣ M i j :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun (congrFun h i) j)
    choose B eq using each
    refine ⟨Matrix.of B, ?_⟩
    ext i j
    simpa [Matrix.mul_apply, Matrix.natCast_apply, ite_mul] using eq i j
  · rintro ⟨B,rfl⟩
    rw [map_mul,map_natCast]
    have h : (k : Matrix (Fin (d+1)) (Fin (d+1)) (ZMod k)) = 0 := by
      rw [← Matrix.diagonal_natCast]; simp
    rw [h,zero_mul]

private theorem geom_divides {d p : ℕ} (A B : IntegralMatrix d)
    (h : reduceMatrix p A = reduceMatrix p B) :
    (p : IntegralMatrix d) ∣ ∑ i ∈ range p, A^i * B^(p-1-i) := by
  apply (reduction_zero _ _).mp
  rw [map_sum]
  calc
    _ = ∑ _i ∈ range p, (reduceMatrix p B)^(p-1) := by
      apply sum_congr rfl
      intro i hi
      rw [map_mul,map_pow,map_pow,h,←pow_add]
      have small := mem_range.mp hi
      congr 1
      omega
    _ = 0 := by
      simp [nsmul_eq_mul, ← Matrix.diagonal_natCast]

/-- Lifting a commuting pair of powers does not require an invertible matrix. -/
theorem lift_step {d p a : ℕ} (A B : IntegralMatrix d) (comm : Commute A B)
    (base : reduceMatrix p A = reduceMatrix p B)
    (div : (p : IntegralMatrix d)^a ∣ A-B) :
    (p : IntegralMatrix d)^(a+1) ∣ A^p - B^p := by
  rw [← comm.geom_sum₂_mul p]
  obtain ⟨U,hu⟩ := geom_divides A B base
  obtain ⟨V,hv⟩ := div
  refine ⟨U*V, ?_⟩
  rw [hu,hv,pow_succ']
  have central := ((Nat.cast_commute p U).pow_left a).eq
  simp only [mul_assoc]
  rw [←mul_assoc U, ←central, mul_assoc]

/-- If two powers agree modulo p, their p^t-th powers agree modulo p^(t+1). -/
theorem lift_powers {d p u v : ℕ} (A : IntegralMatrix d)
    (base : (reduceMatrix p A)^u = (reduceMatrix p A)^v) (t : ℕ) :
    (p : IntegralMatrix d)^(t+1) ∣ A^(u*p^t) - A^(v*p^t) := by
  induction t with
  | zero =>
    simp only [pow_zero,mul_one,zero_add,pow_one]
    apply (reduction_zero p _).mp
    simp only [map_sub,map_pow,base,sub_self]
  | succ t ih =>
    have base' : reduceMatrix p (A^(u*p^t)) = reduceMatrix p (A^(v*p^t)) := by
      simp only [map_pow,pow_mul,base]
    have step := lift_step _ _ (((Commute.refl A).pow_left _).pow_right _) base' ih
    simpa only [pow_succ p t,←Nat.mul_assoc,pow_mul] using step

end StirlingPeriod

namespace StirlingPeriod

open Finset

/-- Raising the transition matrix produces the Stirling numbers of the second kind
in its first row, over any coefficient ring. -/
theorem entry_zero_row (d n : ℕ) {R : Type*} [CommRing R] (j : Fin (d+1)) :
    ((U d R)^n) 0 j = (Nat.stirlingSecond n j.val : R) := by
  induction n generalizing j with
  | zero =>
    by_cases zero : j=0
    · subst j; simp
    · have nz : 0 ≠ j := Ne.symm zero
      have zval : j.val ≠ 0 := fun h => zero (Fin.ext h)
      obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero zval
      simp [nz,ht]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases zero : j.val=0
    · have eq : j=0 := Fin.ext zero
      subst j
      simp [U, Matrix.of_apply]
    · let prev : Fin (d+1) := ⟨j.val-1,by omega⟩
      have pv : prev.val+1=j.val := by dsimp [prev]; omega
      have diff : prev ≠ j := by intro h; rw [h] at pv; omega
      have entry (i : Fin (d+1)) :
          ((U d R)^n) 0 i * U d R i j =
            (if i=j then ((U d R)^n) 0 j * j.val else 0) +
            (if i=prev then ((U d R)^n) 0 prev else 0) := by
        by_cases eq1 : i=j
        · subst i
          simp [U,Ne.symm diff]
        by_cases eq2 : i=prev
        · subst i; simp [U, diff, pv]
        have no : i.val+1 ≠ j.val := fun h => eq2 (Fin.ext (by omega))
        simp [U,eq1,eq2,no]
      simp_rw [entry]
      rw [sum_add_distrib]
      simp only [sum_ite_eq',mem_univ,if_true,ih]
      rw [Nat.stirlingSecond_succ_left _ _ zero, Nat.cast_add, Nat.cast_mul]
      dsimp only [prev]
      ring

end StirlingPeriod

namespace StirlingPeriod

private lemma reduce_step (m k : ℕ) : reduceMatrix k (U m ℤ) = U m (ZMod k) := by
  ext i j
  change ((if i=j then (j.val:ℤ) else if i.val+1=j.val then 1 else 0 : ℤ) : ZMod k) =
    if i=j then (j.val:ZMod k) else if i.val+1=j.val then 1 else 0
  split_ifs <;> simp

/-- Fixed-column lifting, with its initial index and extra p-power explicit. -/
theorem column_shift {p b t m n : ℕ} (hp : p.Prime) (past : p^b*p^t ≤ n)
    (block : (U m (ZMod p))^(p^(b+1)) = (U m (ZMod p))^(p^b)) :
    Nat.stirlingSecond (n+(p-1)*p^b*p^t) m ≡ Nat.stirlingSecond n m [MOD p^(t+1)] := by
  let A := U m ℤ
  let K := p^(t+1)
  let T := U m (ZMod K)
  have base : (reduceMatrix p A)^(p^(b+1)) = (reduceMatrix p A)^(p^b) := by
    simpa only [A,reduce_step] using block
  have raised := lift_powers A base t
  rw [←Nat.cast_pow, ←reduction_zero, map_sub, sub_eq_zero, map_pow, map_pow] at raised
  have reduced : T^(p^(b+1)*p^t) = T^(p^b*p^t) := by
    simpa only [A,reduce_step,T,K] using raised
  have diff : p^(b+1)*p^t = p^b*p^t + (p-1)*p^b*p^t := by
    rw [pow_succ' p b, ←Nat.add_mul, ←one_add_mul]
    have pp := hp.pos
    congr 2
    omega
  have align : n+(p-1)*p^b*p^t = (n-p^b*p^t) + p^(b+1)*p^t := by omega
  have eq : T^(n+(p-1)*p^b*p^t) = T^n := by
    rw [align,pow_add,reduced,←pow_add, Nat.sub_add_cancel past]
  have ent := congrArg (fun M : Matrix (Fin (m+1)) _ (ZMod K) => M 0 (Fin.last m)) eq
  change ((U m (ZMod K))^_) 0 (Fin.last m) = ((U m (ZMod K))^n) 0 (Fin.last m) at ent
  rw [entry_zero_row,entry_zero_row] at ent
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp ent

end StirlingPeriod

namespace StirlingPeriod

/-- The factorial interval absorbs the extra prime-power factor in the period of
the 2j-th Stirling column. The shift by j−1 in its first index is harmless. -/
theorem weighted_shift {p a j : ℕ} (hp : p.Prime) (ha : 0<a) :
    ∃ N, ∀ n ≥ N,
      ((2*j).factorial / j.factorial) * Nat.stirlingSecond (n - 1 + j + (p^a).totient) (2*j) ≡
      ((2*j).factorial / j.factorial) * Nat.stirlingSecond (n - 1 + j) (2*j) [MOD p^a] := by
  let w := (2*j).factorial / j.factorial
  by_cases large : p^a ≤ 2*j
  · have div : p^a ∣ w := BalaStirling.dvd_factorial_ratio (pow_pos hp.pos _) large
    exact ⟨0, fun n _ =>
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left div _)).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left div _)).symm⟩
  · let b := Nat.log p (2*j)
    let t := a - 1 - b
    have small : b < a := Nat.log_lt_of_lt_pow' ha.ne' (by omega)
    have split : b+(t+1)=a := by dsimp [t]; omega
    have decomp : (p^a).totient = (p-1)*p^b*p^t := by
      have ha' : a=(b+t)+1 := by omega
      rw [ha',Nat.totient_prime_pow_succ hp,pow_add]
      ring
    have margin := Nat.lt_pow_succ_log_self hp.one_lt (2*j)
    have block := block_power p (2*j) b hp margin
    have wd : p^b ∣ w := by
      by_cases zj : j=0
      · subst j; simp [b,w]
      · exact BalaStirling.dvd_factorial_ratio (pow_pos hp.pos _)
          (Nat.pow_log_le_self p (by omega : 2*j ≠ 0))
    refine ⟨p^b*p^t+1,?_⟩
    intro n hn
    have past : p^b*p^t ≤ n-1+j := by omega
    have h := column_shift hp past block
    rw [decomp]
    apply (h.mul_left' w).of_dvd
    conv_lhs => rw [←split, pow_add]
    exact Nat.mul_dvd_mul wd (dvd_refl _)

end StirlingPeriod

namespace BalaStirling

open Finset

private abbrev weight (j : ℕ) := Nat.factorial (2*j) / Nat.factorial j

/-- Beyond the cutoff, each new coefficient is divisible by the entire modulus. -/
private theorem trim_sum {k : ℕ} (hk : 0<k) (f : ℕ → ℕ) {n : ℕ} (le : k≤n) :
    (∑ j ∈ range n, weight j * f j) ≡ ∑ j ∈ range k, weight j * f j [MOD k] := by
  induction n, le using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [sum_range_succ]
    have tail : weight n * f n ≡ 0 [MOD k] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (factorial_ratio_tail hk hn) _)
    simpa only [Nat.add_zero] using ih.add tail

/-- Columnwise eventual congruences pass to the row sum at one prime power.
Only finitely many column thresholds enter the common starting index. -/
theorem prime_power_rows {p e : ℕ} (hp : p.Prime)
    (columns : ∀ j : ℕ, ∃ N : ℕ, ∀ n≥N,
      weight j * Nat.stirlingSecond (n-1+j+(p^e).totient) (2*j) ≡ weight j * Nat.stirlingSecond (n-1+j) (2*j) [MOD p^e]) :
    ∃ N : ℕ, ∀ n≥N, OMA.S_oeis_a143138.sequence (n+(p^e).totient) ≡ OMA.S_oeis_a143138.sequence n [MOD p^e] := by
  classical
  choose onset property using columns
  let m := p^e
  have pos : 0<m := pow_pos hp.pos _
  refine ⟨max m ((range m).sup onset),?_⟩
  intro n hn
  have nh : m≤n := (Nat.le_max_left _ _).trans hn
  have shifted : m≤n+m.totient := by omega
  have npos : 0<n := by omega
  unfold OMA.S_oeis_a143138.sequence
  calc
    _ ≡ ∑ j ∈ range m, weight j * Nat.stirlingSecond (n+m.totient-1+j) (2*j) [MOD m] :=
      trim_sum pos _ shifted
    _ ≡ ∑ j ∈ range m, weight j * Nat.stirlingSecond (n-1+j) (2*j) [MOD m] := by
      apply Nat.ModEq.sum
      intro j hj
      have ok : onset j ≤ n :=
        (Finset.le_sup (f:=onset) hj).trans ((Nat.le_max_right _ _).trans hn)
      simpa only [show n+m.totient-1+j = n-1+j+m.totient by omega,m] using property j n ok
    _ ≡ _ [MOD m] := (trim_sum pos _ nh).symm

/-- Assembly of the prime-power column theorem for the exact registered sequence. -/
theorem sequence_of_columns
    (columns : ∀ (p e j : ℕ), p.Prime → 0<e → ∃ N : ℕ, ∀ n≥N,
      weight j * Nat.stirlingSecond (n-1+j+(p^e).totient) (2*j) ≡ weight j * Nat.stirlingSecond (n-1+j) (2*j) [MOD p^e]) :
    ∀ k : ℕ, 0<k → ∃ N : ℕ, ∀ n≥N, (OMA.S_oeis_a143138.sequence (n+k.totient))%k = OMA.S_oeis_a143138.sequence n%k :=
  totient_period_from_prime_powers _ (fun p e hp he => prime_power_rows hp (fun j => columns p e j hp he))

end BalaStirling

theorem OMA.solution : type_of% @OMA.S_oeis_a143138.main :=
  BalaStirling.sequence_of_columns
    (fun p e j hp he => StirlingPeriod.weighted_shift (p:=p) (a:=e) (j:=j) hp he)
