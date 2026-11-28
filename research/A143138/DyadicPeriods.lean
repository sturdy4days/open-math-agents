import proofs.«oeis-a143138»
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic
import Mathlib.Data.Int.ModEq

/-!
# Exact periods of A143138 modulo powers of two

For e ≥ 0, the eventual shifts modulo 2^e are precisely the multiples
of 2^max(e−2,0). Multiplication of the modulus by three introduces the
additional requirement that the shift be even. The modulo-24 pattern
in the OEIS entry starts exactly at row three.
-/

namespace BalaResidues

open Finset

/-- The factorial coefficient in column j. -/
def weight (j : ℕ) := (2*j).factorial / j.factorial

theorem weight_step (j : ℕ) : weight (j+1) = 2*(2*j+1)*weight j := by
  have old := Nat.factorial_dvd_factorial (show j≤2*j by omega)
  have new := Nat.factorial_dvd_factorial (show j+1≤2*(j+1) by omega)
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (j+1))
  change (2*(j+1)).factorial / (j+1).factorial * (j+1).factorial = _
  rw [Nat.div_mul_cancel new,show 2*(j+1)=2*j+1+1 by omega,Nat.factorial_succ, Nat.factorial_succ (2*j)]
  change _ = 2*(2*j+1)*((2*j).factorial / j.factorial)*(j+1).factorial
  rw [Nat.factorial_succ j]
  calc
    _ = 2*(2*j+1)*(j+1)*(2*j).factorial := by ring
    _ = _ := by
      conv_lhs => rw [←Nat.div_mul_cancel old]
      ring

theorem twentyfour_dvd_weight {j : ℕ} (hj : 3≤j) : 24∣weight j := by
  induction j, hj using Nat.le_induction with
  | base => decide +kernel
  | succ n _ ih => rw [weight_step]; exact dvd_mul_of_dvd_right ih _

private theorem states {n : ℕ} (hn : 3≤n) :
    Nat.stirlingSecond n 2 % 12 = (if n%2=0 then 7 else 3) ∧
    Nat.stirlingSecond n 3 % 2 = n%2 := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have one : Nat.stirlingSecond n 1 = 1 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
      exact Nat.stirlingSecond_one_right k
    obtain ⟨i,j⟩ := ih
    rw [Nat.stirlingSecond_succ_left n 2 (by decide), Nat.stirlingSecond_succ_left n 3 (by decide)]
    simp only [show 2-1=1 by decide, show 3-1=2 by decide,one]
    split_ifs at * <;> omega

/-- Bala's example in A143138. The stable residues begin at the third term. -/
theorem mod24_pattern {n : ℕ} (hn : 3≤n) :
    OMA.S_oeis_a143138.sequence n % 24 = if n%2=0 then 14 else 18 := by
  let f (j : ℕ) := weight j * Nat.stirlingSecond (n-1+j) (2*j)
  have trim {k : ℕ} (hk : 3≤k) :
      (∑ j ∈ range k, f j) ≡ ∑ j ∈ range 3,f j [MOD 24] := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [sum_range_succ]
      have tail : f k ≡ 0 [MOD 24] := Nat.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_left (twentyfour_dvd_weight hk) _)
      simpa using ih.add tail
  change (∑ j ∈ range n, f j)%24 = _
  rw [show (∑ j ∈ range n, f j)%24=(∑ j ∈ range 3, f j)%24 from trim hn]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n-1≠0)
  have zero : Nat.stirlingSecond (n-1) 0 = 0 := hk ▸ Nat.stirlingSecond_succ_zero k
  have four := Nat.stirlingSecond_succ_left n 4 (by decide)
  obtain ⟨a,b⟩ := states hn
  simp only [sum_range_succ,sum_range_zero,zero_add,f,
    show weight 0=1 by decide,show weight 1=2 by decide,show weight 2=12 by decide,
    Nat.add_zero,Nat.mul_zero,one_mul,zero,show n-1+1=n by omega,show n-1+2=n+1 by omega]
  change (2*Nat.stirlingSecond n 2+12*Nat.stirlingSecond (n+1) 4)%24 = _
  rw [four]
  simp only [show 4-1=3 by decide]
  split_ifs at * <;> omega

end BalaResidues

namespace BalaResidues

/-- Each step in the factorial coefficient supplies a factor of two. -/
theorem two_pow_dvd_weight (j : ℕ) : 2^j ∣ weight j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', weight_step]
    obtain ⟨u, hu⟩ := ih
    exact ⟨(2*j+1)*u, by rw [hu]; ring⟩

/-- From the fifth column on, all 2j+1 eigenvalues fit in a block of
length 2^(j−1). -/
private theorem high_block_length {j : ℕ} (hj : 5 ≤ j) :
    2*j < 2^(j-2+1) := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [show j+1-2+1 = (j-2+1)+1 by omega, pow_succ]
    omega

/-- In every column j≥5 the weighted Stirling summand is unchanged
modulo 2^(b+3) by a shift of 2^b. The onset is uniform in j. -/
theorem high_column_shift {b j n : ℕ} (hj : 5≤j) (hn : 2^b+1≤n) :
    weight j * Nat.stirlingSecond (n-1+j+2^b) (2*j) ≡
    weight j * Nat.stirlingSecond (n-1+j) (2*j) [MOD 2^(b+3)] := by
  by_cases large : b+3≤j
  · have hd := (pow_dvd_pow 2 large).trans (two_pow_dvd_weight j)
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd _)).symm
  · let e := j-2
    let t := b-e
    have et : e+t=b := by dsimp [e,t]; omega
    have split : j+(t+1)=b+3 := by dsimp [e,t]; omega
    have period : 2^e*2^t=2^b := by rw [←pow_add,et]
    have past : 2^e*2^t≤n-1+j := by rw [period]; omega
    have block := StirlingPeriod.block_power 2 (2*j) e Nat.prime_two (high_block_length hj)
    have h := StirlingPeriod.column_shift Nat.prime_two past block
    simp only [show 2-1=1 by decide,one_mul,period] at h
    apply (h.mul_left' (weight j)).of_dvd
    rw [←split,pow_add]
    exact Nat.mul_dvd_mul (two_pow_dvd_weight j) (dvd_refl _)

end BalaResidues

namespace BalaResidues

open Finset

/-- The contribution of columns zero through four. -/
def low (n : ℕ) : ℕ := ∑ j ∈ range 5, weight j * Nat.stirlingSecond (n-1+j) (2*j)

/-- Inclusion-exclusion expressions for k! times the k-th Stirling column.
The zero-base term vanishes because these expressions are used only for n≥1. -/
private def expSum : ℕ → ℕ → ℤ
  | 1, _ => 1
  | 2, n => -2 + (2:ℤ)^n
  | 3, n => 3 - 3*(2:ℤ)^n + (3:ℤ)^n
  | 4, n => -4 + 6*(2:ℤ)^n - 4*(3:ℤ)^n + (4:ℤ)^n
  | 5, n => 5 - 10*(2:ℤ)^n + 10*(3:ℤ)^n - 5*(4:ℤ)^n + (5:ℤ)^n
  | 6, n => -6 + 15*(2:ℤ)^n - 20*(3:ℤ)^n + 15*(4:ℤ)^n - 6*(5:ℤ)^n + (6:ℤ)^n
  | 7, n => 7 - 21*(2:ℤ)^n + 35*(3:ℤ)^n - 35*(4:ℤ)^n + 21*(5:ℤ)^n - 7*(6:ℤ)^n + (7:ℤ)^n
  | 8, n => -8 + 28*(2:ℤ)^n - 56*(3:ℤ)^n + 70*(4:ℤ)^n - 56*(5:ℤ)^n + 28*(6:ℤ)^n - 8*(7:ℤ)^n + (8:ℤ)^n
  | _, _ => 0

private theorem expSum_step (k n : ℕ) (hk : k<8) :
    expSum (k+1) (n+1) = (k+1:ℤ)*(expSum (k+1) n + expSum k n) := by
  interval_cases k <;> norm_num [expSum, pow_succ] <;> ring

private theorem weighted_stirling (n k : ℕ) (hn : 1≤n) (hk : k≤8) :
    (k.factorial : ℤ)*Nat.stirlingSecond n k = expSum k n := by
  induction n, hn using Nat.le_induction generalizing k with
  | base => interval_cases k <;> decide +kernel
  | succ n hn ih =>
    cases k with
    | zero => simp [expSum]
    | succ k =>
      have h₀ := ih k (by omega)
      have h₁ := ih (k+1) hk
      rw [expSum_step k n (by omega), ←h₁, ←h₀, Nat.stirlingSecond_succ_succ,
        Nat.factorial_succ]
      push_cast
      ring

private theorem low_exact {n : ℕ} (hn : 2≤n) :
    3*(low n : ℤ) =
      -16+79*(2:ℤ)^n-297*(3:ℤ)^n+686*(4:ℤ)^n-950*(5:ℤ)^n+
      774*(6:ℤ)^n-343*(7:ℤ)^n+64*(8:ℤ)^n := by
  have h2 := weighted_stirling n 2 (by omega) (by decide)
  have h4 := weighted_stirling (n+1) 4 (by omega) (by decide)
  have h6 := weighted_stirling (n+2) 6 (by omega) (by decide)
  have h8 := weighted_stirling (n+3) 8 (by omega) (by decide)
  norm_num [Nat.factorial, expSum, pow_add] at h2 h4 h6 h8
  obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n-1≠0)
  have hz : Nat.stirlingSecond (n-1) 0=0 := hs ▸ Nat.stirlingSecond_succ_zero s
  simp only [low,sum_range_succ,sum_range_zero,zero_add,Nat.add_zero,Nat.mul_zero,hz,
    show weight 1=2 by decide,show weight 2=12 by decide,show weight 3=120 by decide,
    show weight 4=1680 by decide,show n-1+1=n by omega,show n-1+2=n+1 by omega,
    show n-1+3=n+2 by omega,show n-1+4=n+3 by omega]
  norm_num
  apply mul_left_cancel₀ (by decide : (8:ℤ)≠0)
  linear_combination 24*h2 + 12*h4 + 4*h6 + h8

/-- After the even powers vanish, the low columns are a linear
combination of the three odd powers and a constant. -/
theorem low_expansion {a n : ℕ} (hn : a+8≤n) :
    3*(low n : ℤ) ≡ -16-297*(3:ℤ)^n-950*(5:ℤ)^n-343*(7:ℤ)^n [ZMOD (2:ℤ)^a] := by
  have ev {x : ℤ} (hx : 2∣x) : (2:ℤ)^a ∣ x^n :=
    (pow_dvd_pow (2:ℤ) (by omega : a≤n)).trans (pow_dvd_pow_of_dvd hx n)
  obtain ⟨v₂,h₂⟩ := ev (by decide : (2:ℤ)∣2)
  obtain ⟨v₄,h₄⟩ := ev (by decide : (2:ℤ)∣4)
  obtain ⟨v₆,h₆⟩ := ev (by decide : (2:ℤ)∣6)
  obtain ⟨v₈,h₈⟩ := ev (by decide : (2:ℤ)∣8)
  rw [low_exact (by omega : 2≤n), Int.modEq_iff_dvd, h₂, h₄, h₆, h₈]
  exact ⟨-79*v₂-686*v₄-774*v₆-64*v₈, by ring⟩

end BalaResidues

namespace BalaResidues

/-- The first significant binary digit of x^(2^b)−1 is unchanged on
squaring and dividing the increment by the new power of two. -/
private theorem binary_lift {x c : ℤ} (seed : ∃ s : ℤ, x^2=1+8*(c+2*s))
    {b : ℕ} (hb : 1≤b) : ∃ s : ℤ, x^(2^b)=1+2^(b+2)*(c+2*s) := by
  induction b, hb using Nat.le_induction with
  | base => exact seed
  | succ b _ ih =>
    obtain ⟨s,hs⟩ := ih
    refine ⟨s+2^b*(c+2*s)^2,?_⟩
    rw [pow_succ (2:ℕ),pow_mul,hs]
    simp only [pow_succ]
    ring

/-- Odd exponential terms that survive in three times the first five columns. -/
def odd_expression (n : ℕ) : ℤ :=
  -16-297*3^n-950*5^n-343*7^n

theorem odd_expression_shift {b : ℕ} (hb : 1≤b) (n : ℕ) :
    odd_expression (n+2^b) ≡ odd_expression n + 3*2^(b+2) [ZMOD (2:ℤ)^(b+3)] := by
  obtain ⟨s,hs⟩ := binary_lift (x:=3) (c:=1) ⟨0,by decide⟩ hb
  obtain ⟨u,hu⟩ := binary_lift (x:=5) (c:=1) ⟨1,by decide⟩ hb
  obtain ⟨v,hv⟩ := binary_lift (x:=7) (c:=0) ⟨3,by decide⟩ hb
  obtain ⟨w,hw⟩ := (show Odd ((3:ℤ)^n) from (by decide : Odd (3:ℤ)).pow)
  rw [Int.modEq_iff_dvd]
  refine ⟨150+297*w + 297*3^n*s + 475*5^n*(1+2*u)+343*7^n*v,?_⟩
  simp only [odd_expression,pow_add (3:ℤ) n,pow_add (5:ℤ) n,pow_add (7:ℤ) n,hs,hu,hv,zero_add]
  rw [show (2:ℤ)^(b+3)=2^(b+2)*2 from pow_succ _ _,hw]
  ring

end BalaResidues

namespace BalaResidues

open Finset

local notation "term" => OMA.S_oeis_a143138.sequence

private def entry (n j : ℕ) : ℕ := weight j * Nat.stirlingSecond (n-1+j) (2*j)

/-- The low columns carry one fixed half-modulus increment per half-period. -/
private theorem low_increment (L : ℕ → ℕ)
    (expansion : ∀ a n : ℕ, a+8≤n → 3*(L n:ℤ) ≡ odd_expression n [ZMOD (2:ℤ)^a])
    {b n : ℕ} (hb : 1≤b) (hn : b+11≤n) :
    L (n+2^b) ≡ L n+2^(b+2) [MOD 2^(b+3)] := by
  have now := expansion (b+3) n (by omega)
  have later := expansion (b+3) (n+2^b) (hn.trans (Nat.le_add_right _ _))
  have lift := (later.trans (odd_expression_shift hb n)).trans
    (now.symm.add (Int.ModEq.refl (3*(2:ℤ)^(b+2))))
  have nat : 3*L (n+2^b) ≡ 3*(L n+2^(b+2)) [MOD 2^(b+3)] := by
    apply Int.natCast_modEq_iff.mp
    push_cast
    simpa only [mul_add] using lift
  exact Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 2 3).pow_left _) nat

/-- The stable half-period interchanges the two lifts of a residue modulo the
previous power of two. The threshold is sufficient for all columns. -/
theorem increment_of_expansion (L : ℕ → ℕ)
    (value : ∀ n : ℕ, L n = ∑ j ∈ range 5, weight j*Nat.stirlingSecond (n-1+j) (2*j))
    (expansion : ∀ a n : ℕ, a+8≤n → 3*(L n:ℤ) ≡ odd_expression n [ZMOD (2:ℤ)^a])
    {b n : ℕ} (hb : 1≤b) (hn : max (b+11) (2^b+1)≤n) :
    term (n+2^b) ≡ term n+2^(b+2) [MOD 2^(b+3)] := by
  let m := 2^(b+3)
  have h5 : 5≤n := by omega
  have split (k : ℕ) : ∑ j∈range n,entry k j =
      L k + ∑ j∈Ico 5 n,entry k j := by
    rw [value]; exact (sum_range_add_sum_Ico (entry k) h5).symm
  have low := low_increment L expansion hb (by omega : b+11≤n)
  have high : (∑ j∈Ico 5 n,entry (n+2^b) j) ≡ ∑ j∈Ico 5 n,entry n j [MOD m] := by
    apply Nat.ModEq.sum
    intro j hj
    have align : n+2^b-1+j = n-1+j+2^b := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
      rw [hk,Nat.succ_add,Nat.succ_sub_one,Nat.succ_sub_one]
      exact Nat.add_right_comm _ _ _
    simpa only [m,entry,align] using high_column_shift (b:=b) (j:=j) (n:=n) (mem_Ico.mp hj).1 (by omega)
  have trim {k : ℕ} (le : n≤k) :
      (∑ j∈range k,entry (n+2^b) j) ≡ ∑ j∈range n,entry (n+2^b) j [MOD m] := by
    induction k, le using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      rw [sum_range_succ]
      have div := (pow_dvd_pow 2 (by omega : b+3≤j)).trans (two_pow_dvd_weight j)
      have nul : entry (n+2^b) j ≡ 0 [MOD m] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left div _)
      simpa using ih.add nul
  change (∑ j∈range (n+2^b),entry (n+2^b) j) ≡
    (∑ j∈range n,entry n j)+2^(b+2) [MOD m]
  apply (trim (Nat.le_add_right _ _)).trans
  rw [split,split]
  simpa only [Nat.add_right_comm (L n)] using low.add high

end BalaResidues

namespace BalaResidues

local notation "s" => OMA.S_oeis_a143138.sequence

/-- t is an eventual shift, including zero, for the registered sequence. -/
def PeriodMod (m t : ℕ) : Prop := ∃ N : ℕ, ∀ n≥N, s (n+t) ≡ s n [MOD m]

private theorem mod8 {n : ℕ} (h : 3≤n) : s n % 8 = if n%2=0 then 6 else 2 := by
  have small := mod24_pattern h
  have trim := Nat.mod_mod_of_dvd (s n) (by decide : 8∣24)
  rw [small] at trim
  split_ifs at * <;> omega

theorem half_shift (b : ℕ) : ∃ N : ℕ, ∀ n≥N,
    s (n+2^b) ≡ s n+2^(b+2) [MOD 2^(b+3)] := by
  by_cases zero : b=0
  · subst b
    refine ⟨3,fun n hn => ?_⟩
    change s (n+1)%8=(s n+4)%8
    rw [Nat.add_mod,mod8 hn,mod8 (by omega : 3≤n+1)]
    split_ifs <;> omega
  · exact ⟨max (b+11) (2^b+1),fun n h => increment_of_expansion low (fun _ => rfl)
      (fun _ _ ha => low_expansion ha) (by omega) h⟩

private theorem period_multiple {m t : ℕ} (period : PeriodMod m t) (k : ℕ) : PeriodMod m (t*k) := by
  obtain ⟨N,hN⟩ := period
  exact ⟨N,BalaStirling.eventually_period_multiple hN k⟩

private theorem period_cancel {m a b : ℕ} (sum : PeriodMod m (a+b)) (right : PeriodMod m b) :
    PeriodMod m a := by
  obtain ⟨u,hu⟩ := sum
  obtain ⟨v,hv⟩ := right
  refine ⟨max u v,fun n hn => ?_⟩
  have h := (hv (n+a) (by omega)).symm
  rw [Nat.add_assoc] at h
  exact h.trans (hu n (by omega))

theorem periods_from_three (b t : ℕ) : PeriodMod (2^(b+3)) t ↔ 2^(b+1)∣t := by
  let H := 2^b
  let D := 2^(b+2)
  let M := 2^(b+3)
  obtain ⟨N,hN⟩ := half_shift b
  have twice : D+D=M := by dsimp [D,M]; rw [pow_succ 2 (b+2)]; omega
  have expand : 2^(b+1)=H*2 := pow_succ _ _
  have yes : PeriodMod M (H*2) := by
    refine ⟨N,fun n hn => ?_⟩
    have large := (hN (n+H) (hn.trans (Nat.le_add_right _ _))).trans ((hN n hn).add_right D)
    change s (n+H+H) ≡ s n+D+D [MOD M] at large
    rw [Nat.add_assoc,←Nat.mul_two] at large
    apply large.trans
    rw [Nat.add_assoc,twice]
    simp [Nat.ModEq]
  have no : ¬PeriodMod M H := by
    rintro ⟨K,hK⟩
    let n := max K N
    have impossible := (hK n (Nat.le_max_left _ _)).symm.trans (hN n (Nat.le_max_right _ _))
    change s n ≡ s n+D [MOD M] at impossible
    have dvd := (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp impossible
    rw [Nat.add_sub_cancel_left] at dvd
    have pos : 0<D := pow_pos (by decide) _
    have order := Nat.le_of_dvd pos dvd
    omega
  rw [expand]
  constructor
  · intro per
    by_contra fail
    have tn : t≠0 := fun h => fail (by simp [h])
    obtain ⟨e,u,ou,form⟩ := Nat.exists_eq_two_pow_mul_odd tn
    have eb : e≤b := by
      by_contra! high
      apply fail
      rw [←expand,form]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ high) _
    have comp := period_multiple per (2^(b-e))
    have align : t*2^(b-e)=H*u := by
      rw [form,Nat.mul_right_comm,←pow_add,show e+(b-e)=b by omega]
    rw [align] at comp
    obtain ⟨k,hk⟩ := ou
    have eq : H*u=H+(H*2)*k := by rw [hk]; ring
    rw [eq] at comp
    exact no (period_cancel comp (period_multiple yes k))
  · rintro ⟨k,rfl⟩
    exact period_multiple yes k

/-- The exact eventual period modulo 2^a is 2^(a−2), with truncated natural subtraction. -/
theorem dyadic_periods (a t : ℕ) : PeriodMod (2^a) t ↔ 2^(a-2) ∣ t := by
  by_cases big : 3≤a
  · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' big
    simpa only [show b+3-2=b+1 by omega] using periods_from_three b t
  · have dvd : 2^a ∣ 8 := pow_dvd_pow 2 (by omega : a≤3)
    have small : 2^a ∣ 4 := pow_dvd_pow 2 (by omega : a≤2)
    have constant {n : ℕ} (hn : 3≤n) : s n ≡ 2 [MOD 2^a] := by
      have h := mod8 hn
      split_ifs at h with even
      · have base : s n ≡ 6 [MOD 8] := h
        have diff : 6 ≡ 2 [MOD 2^a] := (Nat.modEq_iff_dvd' (by decide : 2≤6)).mpr small |>.symm
        exact (base.of_dvd dvd).trans diff
      · exact (show s n ≡ 2 [MOD 8] from h).of_dvd dvd
    simp only [show a-2=0 by omega,pow_zero,one_dvd,iff_true]
    exact ⟨3,fun n hn => (constant (n:=n+t) (hn.trans (Nat.le_add_right _ _))).trans (constant hn).symm⟩

end BalaResidues

namespace BalaResidues

local notation "s" => OMA.S_oeis_a143138.sequence

/-- The least positive eventual period modulo every power of two. -/
theorem least_dyadic_period (e : ℕ) :
    IsLeast {t : ℕ | 0<t ∧ PeriodMod (2^e) t} (2^(e-2)) := by
  refine ⟨⟨pow_pos (by decide) _, (dyadic_periods _ _).mpr (dvd_refl _)⟩,?_⟩
  intro t ht
  exact Nat.le_of_dvd ht.1 ((dyadic_periods _ _).mp ht.2)

private theorem mod3 {n : ℕ} (h : 3≤n) :
    s n % 3 = if n%2=0 then 2 else 0 := by
  have trim := Nat.mod_mod_of_dvd (s n) (by decide : 3∣24)
  rw [mod24_pattern h] at trim
  split_ifs at * <;> omega

/-- Modulo three, the eventual shifts are precisely the even shifts. -/
theorem ternary_periods (t : ℕ) : PeriodMod 3 t ↔ 2∣t := by
  constructor
  · rintro ⟨N,hN⟩
    let n := 2*(N+3)
    have hn : 3≤n := by dsimp [n]; omega
    have equality := hN n (by dsimp [n]; omega)
    change s (n+t)%3=s n%3 at equality
    rw [mod3 hn,mod3 (hn.trans (Nat.le_add_right _ _))] at equality
    dsimp [n] at equality
    split_ifs at equality <;> omega
  · intro even
    refine ⟨3,fun n hn => ?_⟩
    change s (n+t)%3=s n%3
    rw [mod3 hn,mod3 (hn.trans (Nat.le_add_right _ _))]
    split_ifs <;> omega

/-- The complete set of eventual shifts for a power of two times three. -/
theorem mixed_periods (e t : ℕ) :
    PeriodMod (3*2^e) t ↔ Nat.lcm 2 (2^(e-2)) ∣ t := by
  constructor
  · rintro ⟨N,hN⟩
    apply Nat.lcm_dvd
    · apply (ternary_periods t).mp
      exact ⟨N,fun n hn => (hN n hn).of_dvd (dvd_mul_right _ _)⟩
    · apply (dyadic_periods e t).mp
      exact ⟨N,fun n hn => (hN n hn).of_dvd (dvd_mul_left _ _)⟩
  · intro h
    obtain ⟨N,hN⟩ := (ternary_periods t).mpr ((Nat.dvd_lcm_left _ _).trans h)
    obtain ⟨M,hM⟩ := (dyadic_periods e t).mpr ((Nat.dvd_lcm_right _ _).trans h)
    refine ⟨max N M,fun n hn => ?_⟩
    exact (Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 3 2).pow_right e)).mp
      ⟨hN n (by omega),hM n (by omega)⟩

theorem least_mixed_period (e : ℕ) :
    IsLeast {t : ℕ | 0<t ∧ PeriodMod (3*2^e) t} (Nat.lcm 2 (2^(e-2))) := by
  refine ⟨⟨Nat.lcm_pos (by decide) (pow_pos (by decide) _), (mixed_periods _ _).mpr (dvd_refl _)⟩,?_⟩
  intro t ht
  exact Nat.le_of_dvd ht.1 ((mixed_periods _ _).mp ht.2)

/-- The shift of two modulo twenty-four begins exactly at index three. -/
theorem mod24_onset (N : ℕ) :
    (∀ n≥N, s (n+2) ≡ s n [MOD 24]) ↔ 3≤N := by
  constructor
  · intro h
    by_contra! small
    have eq := h 2 (by omega)
    exact (by decide +kernel : ¬s (2+2) ≡ s 2 [MOD 24]) eq
  · intro h n hn
    change s (n+2)%24=s n%24
    rw [mod24_pattern (h.trans hn),mod24_pattern (show 3≤n+2 by omega)]
    split_ifs <;> omega

end BalaResidues
