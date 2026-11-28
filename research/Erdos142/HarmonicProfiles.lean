import TypicalScales

/-!
# Roth profiles outside a set of lengths of logarithmic density zero

This companion transfers uniform dyadic prefix estimates to every length in the upper
half of an interval, then sums over exceptional dyadic blocks. See `HarmonicProfiles.md`.
-/

namespace RothScales
open Finset Real Filter
open scoped Topology

/-- Exceptional interval length for the simultaneous profile of R and all maximizers. -/
def BadLength (N : ℕ) (ε : ℝ) : Prop :=
  ∃ n ≤ N, ε < |(rothNumberNat n:ℝ)/rothNumberNat N - (n:ℝ)/N| ∨
    ∃ A : Finset ℕ, A⊆range N ∧ ThreeAPFree (A:Set ℕ) ∧ A.card=rothNumberNat N ∧
      ε < |((A ∩ range n).card:ℝ)/rothNumberNat N - (n:ℝ)/N|

theorem badLength_pow (q j h : ℕ) (ε : ℝ) : BadLength (q^(j+h)) ε ↔ BadProfile q j h ε := by
  simp only [BadLength,BadProfile,Nat.cast_pow]

private theorem arithmetic_transfer {ε s r x t v : ℝ} (he : 0<ε) (he1 : ε≤1)
    (sp : 0<s) (rp : 0<r) (t0 : 0≤t) (t1 : t≤1) (vp : 1/2≤v)
    (ratio : |r/s-v|≤ε/8) (lo : t*v-2*(ε/8) ≤ x/s) (hi : x/s ≤ t*v+ε/8) :
    |x/r-t|≤ε := by
  obtain ⟨d1,d2⟩ := abs_le.1 ratio
  have xt : |x/s-t*(r/s)| ≤ 3*(ε/8) := by
    rw [abs_le]
    have hl := mul_le_mul_of_nonneg_left d1 t0
    have hu := mul_le_mul_of_nonneg_left d2 t0
    have ht := mul_nonneg (sub_nonneg.2 t1) he.le
    constructor <;> nlinarith
  have rden := div_pos rp sp
  have denlow : 3/8 ≤ r/s := by linarith
  have cmp : 3*(ε/8) ≤ ε*(r/s) := by nlinarith [mul_le_mul_of_nonneg_left denlow he.le]
  have clean : x/r-t=(x/s-t*(r/s))/(r/s) := by field_simp
  rw [clean,abs_div,abs_of_pos rden]
  exact (div_le_iff₀ rden).2 (xt.trans cmp)

/-- A good dyadic endpoint controls the profiles of every length in its upper half. -/
theorem bad_implies_dyadic {M Q : ℕ} (hm : 0<M) (lo : Q≤2*M) (hi : M≤Q) {ε : ℝ} (he : 0<ε) (he1 : ε≤1)
    (bad : BadLength M ε) : BadLength Q (ε/8) := by
  by_contra good
  have qr : 0 < (Q:ℝ) := by exact_mod_cast (show 0<Q by omega)
  have mr : 0 < (M:ℝ) := by exact_mod_cast hm
  have s := rpos (show 0<Q by omega)
  have rel (n : ℕ) (hn : n≤Q) : |(rothNumberNat n:ℝ)/rothNumberNat Q - (n:ℝ)/Q| ≤ ε/8 := by
    by_contra! huge
    exact good ⟨n,hn,Or.inl huge⟩
  obtain ⟨n,hn,badpos⟩ := bad
  have vp : (1:ℝ)/2 ≤ M/Q := by
    apply (le_div_iff₀ qr).2
    have h : (Q:ℝ) ≤ 2*M := by exact_mod_cast lo
    linarith
  have t1 : (n:ℝ)/M ≤ 1 := (div_le_one mr).2 (by exact_mod_cast hn)
  have tv : ((n:ℝ)/M)*((M:ℝ)/Q)=(n:ℝ)/Q := by field_simp
  have comp : ((M-n:ℕ):ℝ)/Q=(M:ℝ)/Q-(n:ℝ)/Q := by rw [Nat.cast_sub hn,sub_div]
  have applyBound (x : ℝ) (top : x≤rothNumberNat n) (rest : (rothNumberNat M:ℝ)-x≤rothNumberNat (M-n)) :
      |x/rothNumberNat M - (n:ℝ)/M|≤ε := by
    apply arithmetic_transfer he he1 s (rpos hm) (by positivity) t1 vp (rel M hi)
    · rw [tv]
      have upper := (abs_le.1 (rel (M-n) (by omega))).2
      rw [comp] at upper
      have lower := (abs_le.1 (rel M hi)).1
      have remainder := div_le_div_of_nonneg_right rest s.le
      rw [sub_div] at remainder
      linarith
    · rw [tv]; have upper := (abs_le.1 (rel n (hn.trans hi))).2
      linarith [div_le_div_of_nonneg_right top s.le]
  rcases badpos with bp|⟨A,hA,hf,opt,bp⟩
  · have add := rothNumberNat_add_le n (M-n)
    rw [Nat.add_sub_of_le hn] at add
    have b : (rothNumberNat M:ℝ) ≤ rothNumberNat n + (rothNumberNat (M-n):ℝ) := by exact_mod_cast add
    exact bp.not_ge (applyBound _ le_rfl (by linarith))
  · have left : (A ∩ range n).card ≤ rothNumberNat n :=
      (hf.mono (show (↑(A ∩ range n):Set ℕ)⊆A from fun _ hx => (mem_inter.1 hx).1)).le_addRothNumber inter_subset_right
    have right : (A \ range n).card ≤ addRothNumber (Ico n M) := by
      apply (hf.mono (show (↑(A \ range n):Set ℕ) ⊆ A from fun _ hx => (mem_sdiff.1 hx).1)).le_addRothNumber
      intro x hx; obtain ⟨hxA,hxn⟩ := mem_sdiff.1 hx
      exact mem_Ico.2 ⟨by simpa using hxn,mem_range.1 (hA hxA)⟩
    rw [addRothNumber_Ico,card_sdiff,Finset.inter_comm] at right
    have cap : (rothNumberNat M:ℝ)-(A∩range n).card ≤ rothNumberNat (M-n) := by
      rw [← opt]; exact_mod_cast (show (A.card:ℤ)-(A ∩ range n).card ≤ rothNumberNat (M-n) by omega)
    exact bp.not_ge (applyBound _ (by exact_mod_cast left) cap)

open Classical in
noncomputable def badWeight (X : ℕ) (ε : ℝ) : ℝ :=
  ∑ n ∈ Ico 1 X, if BadLength n ε then (1:ℝ)/n else 0

private theorem weight_mono {X Y : ℕ} (xy : X≤Y) (ε : ℝ) : badWeight X ε ≤ badWeight Y ε := by
  classical
  apply sum_le_sum_of_subset_of_nonneg (fun n hn => mem_Ico.2 ⟨(mem_Ico.1 hn).1,((mem_Ico.1 hn).2).trans_le xy⟩)
  intro n _ _; split <;> positivity

/-- The full harmonic weight of exceptional integer lengths, grouped into dyadic blocks. -/
theorem dyadic_harmonic_budget (m : ℕ) {ε : ℝ} (he : 0<ε) (he1 : ε≤1) :
    badWeight (2^m) ε ≤ (badProfiles 2 0 (m+1) (ε/8)).card := by
  classical
  let P (j : ℕ) := BadProfile 2 (j+1) 0 (ε/8)
  have indu (b : ℕ) : badWeight (2^b) ε ≤ (∑ j ∈ range b, if P j then (1:ℝ) else 0) := by
    induction b with
    | zero => simp [badWeight]
    | succ b ih =>
      have bp : 0<(2:ℕ)^b := pow_pos (by decide) _
      have ble : (2:ℕ)^b ≤ 2^(b+1) := by rw [pow_succ]; omega
      have block (n : ℕ) (hn : n∈Ico (2^b) (2^(b+1))) :
          (if BadLength n ε then 1/(n:ℝ) else 0) ≤ (if P b then 1/((2:ℕ)^b:ℝ) else 0) := by
        split
        · rename_i bad
          have h := bad_implies_dyadic (M:=n) (Q:=2^(b+1)) (by have := mem_Ico.1 hn; omega)
            (by rw [pow_succ]; have := (mem_Ico.1 hn).1; omega) (mem_Ico.1 hn).2.le he he1 bad
          have hb : P b := (badLength_pow 2 (b+1) 0 _).1 (by simpa using h)
          rw [if_pos hb]; apply one_div_le_one_div_of_le (by exact_mod_cast bp)
          exact_mod_cast (mem_Ico.1 hn).1
        · split <;> positivity
      have hlocal := sum_le_sum block
      have edge : 2^(b+1)-2^b = (2:ℕ)^b := by rw [pow_succ]; omega
      simp only [sum_const,Nat.card_Ico,edge,nsmul_eq_mul] at hlocal
      have use : _ ≤ (if P b then (1:ℝ) else 0) := hlocal.trans_eq (by by_cases hP : P b <;> simp [hP])
      rw [sum_range_succ]
      have decomp := sum_Ico_consecutive (f:=fun n => if BadLength n ε then (1:ℝ)/n else 0) (by omega : 1≤2^b) ble
      unfold badWeight at *
      rw [← decomp]
      exact add_le_add ih use
  apply (indu m).trans
  let S := (range m).filter P
  have eq : (∑ j ∈ range m, if P j then (1:ℝ) else 0) = S.card := by simp [S]
  rw [eq]; exact_mod_cast (card_le_card_of_injOn (s:=S) (t:=badProfiles 2 0 (m+1) (ε/8)) (fun j=>j+1)
    (fun j hj => mem_filter.2 ⟨mem_range.2 (by change j + 1 < m + 1; have := mem_range.1 (mem_filter.1 hj).1; omega),(mem_filter.1 hj).2⟩)
    (fun _ _ _ _ hx => Nat.add_right_cancel hx))
/-- The exceptional integer lengths have logarithmic density zero. -/
theorem bad_lengths_log_density_zero {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    Tendsto (fun X : ℕ => badWeight X ε / Real.log X) atTop (𝓝 0) := by
  let b (X : ℕ) := Nat.log 2 X
  have grows : Tendsto (fun X : ℕ => b X+2) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop ((2:ℕ)^k)] with X hx
    have h := Nat.log_mono_right (b:=2) hx
    rw [Nat.log_pow (by decide)] at h
    dsimp [b]; omega
  let g (k : ℕ) : ℝ := (badProfiles 2 0 k (ε/8)).card
  have freq : Tendsto (fun X : ℕ => g (b X+2)/((b X+2:ℕ):ℝ)) atTop (𝓝 0) :=
    (bad_profile_density_zero (q:=2) (by decide) (by positivity : 0<ε/8) (by linarith)).comp grows
  have l2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have slim : Tendsto (fun X : ℕ => (3/Real.log 2)*(g (b X+2)/((b X+2:ℕ):ℝ))) atTop (𝓝 0) := by
    simpa using freq.const_mul (3/Real.log 2)
  apply squeeze_zero' _ _ slim
  · filter_upwards [eventually_ge_atTop 2] with X hx
    have w : 0≤badWeight X ε := by unfold badWeight; apply sum_nonneg; intro n _; split <;> positivity
    exact div_nonneg w (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega)))
  · filter_upwards [eventually_ge_atTop 2] with X hx
    have large := Nat.lt_pow_succ_log_self (b:=2) (by decide) X
    have small := Nat.pow_log_le_self 2 (show X≠0 by omega)
    have le : badWeight X ε ≤ g (b X+2) := (weight_mono large.le ε).trans (dyadic_harmonic_budget (b X+1) he he1)
    have lp : 0<Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    have epos : 1 ≤ b X := by
      have h := Nat.log_mono_right (b:=2) hx; norm_num at h; exact h
    have cast : (2:ℝ)^(b X) ≤ X := by exact_mod_cast small
    have logs := Real.log_le_log (by positivity) cast
    rw [Real.log_pow] at logs
    have three : ((b X+2:ℕ):ℝ) * Real.log 2 ≤ 3*Real.log X := by
      push_cast; nlinarith [mul_nonneg (sub_nonneg.2 (by exact_mod_cast epos) : 0 ≤ (b X:ℝ)-1) l2.le]
    have bpos : 0<((b X+2:ℕ):ℝ) := by positivity
    have ratio : 1/Real.log X ≤ (3/Real.log 2)/((b X+2:ℕ):ℝ) := by
      apply (div_le_div_iff₀ lp bpos).2
      rw [one_mul,div_mul_eq_mul_div]; exact (le_div_iff₀ l2).2 (by linarith)
    have non : 0≤g (b X+2) := by dsimp [g]; positivity
    calc
      _ ≤ g (b X+2) / Real.log X := div_le_div_of_nonneg_right le lp.le
      _ = g (b X+2) * (1/Real.log X) := by ring
      _ ≤ g (b X+2) * ((3/Real.log 2)/((b X+2:ℕ):ℝ)) := mul_le_mul_of_nonneg_left ratio non
      _ = _ := by ring
end RothScales

#print axioms RothScales.bad_implies_dyadic
#print axioms RothScales.dyadic_harmonic_budget
#print axioms RothScales.bad_lengths_log_density_zero
