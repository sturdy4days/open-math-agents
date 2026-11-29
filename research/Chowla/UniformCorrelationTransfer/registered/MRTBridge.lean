import MRTInterface
import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1

/-! The corrected Matomäki–Radziwiłł–Tao short-interval bound in OAI's
published normalization implies the arithmetic child of merged reduction #9867. -/

namespace ChowlaMRTBridge

open OAI.TwoPointCorrelations Finset Filter
open scoped Topology

private noncomputable def window (D : ℕ) (α : ℝ) (v : ℕ) : ℂ :=
  ∑ r ∈ range D, liouville (v+r+1) * additiveCharacter α r

private theorem norm_window (D : ℕ) (α : ℝ) (v : ℕ) :
    ‖window D α v‖ = ‖shortExponentialSum liouville D α v‖ := by
  rw [norm_shortExponentialSum_eq_window]
  have phase : shortWindowSum liouville D α v = window D α v * additiveCharacter α 1 := by
    simp only [shortWindowSum, window, sum_mul, additiveCharacter_nat_add, mul_assoc]
  rw [phase, norm_mul, norm_additiveCharacter, mul_one]

private theorem bound_window (D : ℕ) (α : ℝ) (v : ℕ) : ‖window D α v‖ ≤ D := by
  unfold window
  calc
    _ ≤ ∑ r ∈ range D, ‖liouville (v+r+1) * additiveCharacter α r‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ range D, (1:ℝ) := by
      apply sum_le_sum
      intro r _
      rw [norm_mul, norm_additiveCharacter, mul_one]
      simp [liouville, ArithmeticFunction.liouville_apply (Nat.succ_ne_zero _)]
    _ = _ := by simp

private theorem shifted_prefix (f : ℕ → ℝ) (h : ∀ x, 0 ≤ f x) (N b : ℕ) (hb : b ≤ N) :
    (∑ x ∈ range N, f (b+x)) ≤ ∑ x ∈ range (2*N), f x := by
  calc
    _ ≤ ∑ x ∈ range (b+N), f x := by
      rw [sum_range_add]
      exact le_add_of_nonneg_left (sum_nonneg fun x _ => h x)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun x _ _ => h x)

private theorem log_bound (u : ℝ) (hu : 0 < u) :
    ∃ M : ℕ, ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, M ≤ m → mrtShortError (2*N) (2*m) ≤ u := by
  have dbl : Tendsto (fun m : ℕ => ((2*m : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun n =>
      (eventually_ge_atTop n).mono fun m hm => by omega)
  have lg := Real.tendsto_log_atTop.comp dbl
  have h1 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp lg
  have h2 := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/700)).comp lg
  obtain ⟨M, hm⟩ := eventually_atTop.1 (h1.eventually_lt_const (show 0 < u/2 by linarith))
  refine ⟨M, ?_⟩
  filter_upwards [h2.eventually_lt_const (show 0 < u/2 by linarith)] with N hN
  intro m h
  have H : Real.log (Real.log ((2*m:ℕ):ℝ)) / Real.log ((2*m:ℕ):ℝ) < u/2 := hm m h
  change Real.log ((2*N:ℕ):ℝ) ^ (-(1/700:ℝ)) < u/2 at hN
  dsimp only [mrtShortError]
  linarith

theorem local_energy_of_MRT (mrt : MRTLiouvilleShortInput) :
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1.H1 := by
  obtain ⟨C, hC, hmrt⟩ := mrt
  intro e he
  obtain ⟨M, hM⟩ := log_bound (e/(8*C)) (by positivity)
  refine ⟨max 5 M, ?_⟩
  filter_upwards [hM] with N cut
  intro m hm mp sq b hb α
  have mN : m ≤ N := by nlinarith only [sq, mp]
  have bnd := hmrt (2*N) (2*m) (by omega) (by omega) α
  have tail := cut m (by omega)
  have sumline : (∑ x ∈ range N, ‖window (2*m) α (b+x)‖) ≤
      C * ((2*m : ℕ):ℝ) * ((2*N : ℕ):ℝ) * mrtShortError (2*N) (2*m) := by
    calc
      _ ≤ ∑ x ∈ range (2*N), ‖window (2*m) α x‖ := shifted_prefix _ (fun _ => norm_nonneg _) _ _ hb
      _ = shortExponentialIntegral liouville (2*N) (2*m) α := by
        rw [shortExponentialIntegral_eq_sum]
        exact sum_congr rfl fun x _ => norm_window _ _ _
      _ ≤ _ := bnd
  change (∑ x ∈ range N, ‖window (2*m) α (b+x)‖^2) ≤ e * (m:ℝ)^2 * (N:ℝ)
  calc
    _ ≤ ∑ x ∈ range N, ((2*m:ℕ):ℝ) * ‖window (2*m) α (b+x)‖ := by
      apply sum_le_sum
      intro x _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (bound_window _ _ _) (norm_nonneg _)
    _ = _ := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left sumline (by positivity : 0≤((2*m:ℕ):ℝ))
    _ ≤ ((2*m:ℕ):ℝ) * (C * ((2*m:ℕ):ℝ) * ((2*N:ℕ):ℝ) * (e/(8*C))) := by
      gcongr
    _ = _ := by push_cast; field_simp; ring

end ChowlaMRTBridge

#print axioms ChowlaMRTBridge.local_energy_of_MRT
