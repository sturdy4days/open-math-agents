import OAI.Combinatorics.Progressions.Results.Basic
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2

/-!
The quantitative conclusion in OpenAI's progressions library suffices for any
fixed power of the logarithm many colors. The exponent in its definition is on
`log (log N)`, whereas the stronger bound printed in the paper uses `log N`.
-/
namespace Erdos142Coloring

open Filter OAI.Erdos3 Real

/-- Every fixed integer power of `ceil(log N) + 1` is eventually absorbed. -/
theorem color_factor (m : ℕ) {C c η : ℝ} (hC : 0 < C) (hc : 0 < c) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop,
      ((((⌈log (N : ℝ)⌉₊ + 1) ^ m : ℕ) : ℝ) * C *
        exp (-c * (log (log N)) ^ (1 + η))) < 1 := by
  have hL : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hX : Tendsto (fun N : ℕ => log (log (N : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp hL
  have hP := (tendsto_rpow_atTop hη).comp hX
  filter_upwards [hL.eventually_ge_atTop 2, hX.eventually_gt_atTop 0,
    hX.eventually_gt_atTop (m * log 2 + log C),
    hP.eventually_ge_atTop (((m : ℝ) + 1) / c)] with N hL2 hx0 hxBig hPower
  let L := log (N : ℝ)
  let x := log L
  change 2 ≤ L at hL2
  change 0 < x at hx0
  change m * log 2 + log C < x at hxBig
  change ((m : ℝ) + 1) / c ≤ x ^ η at hPower
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ L by linarith)
  have hround : ((⌈L⌉₊ + 1 : ℕ) : ℝ) ≤ 2 * L := by push_cast; linarith
  have hlog : log (2 * L) = log 2 + x := log_mul (by norm_num) (by linarith)
  have hExp : c * x ^ (1 + η) ≥ ((m : ℝ) + 1) * x := by
    rw [Real.rpow_add hx0, Real.rpow_one]
    have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hPower) hx0.le
    linarith only [hh,show x ^ η * c * x = c * (x * x ^ η) by ring]
  change (((⌈L⌉₊ + 1) ^ m : ℕ) : ℝ) * C * exp (-c * x ^ (1 + η)) < 1
  push_cast only [Nat.cast_pow]
  calc
    _ ≤ (2 * L) ^ m * C * exp (-c * x ^ (1 + η)) := by
      gcongr
    _ = exp ((m : ℝ) * (log 2 + x) + log C - c * x ^ (1 + η)) := by
      rw [← hlog, sub_eq_add_neg, exp_add, exp_add, exp_log hC, exp_nat_mul,
        exp_log (show 0 < 2 * L by linarith)]
      ring
    _ < exp 0 := by apply exp_lt_exp.mpr; linarith
    _ = 1 := exp_zero

/-- Fixed-length progressions for any prescribed polylogarithmic color budget. -/
theorem all_log_powers (h : QuantitativeDensityTheorem) (k m : ℕ) (hk : 3 ≤ k) :
    ∀ᶠ N : ℕ in atTop, ∀ color : ℕ → Fin ((⌈log (N : ℝ)⌉₊ + 1) ^ m),
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
        a + i * d ∈ Finset.Icc 1 N ∧ color (a + i * d) = color a := by
  obtain ⟨C, c, η, hC, hc, hη, hbound⟩ := h k hk
  filter_upwards [color_factor m hC hc hη, eventually_ge_atTop (3 : ℕ)] with N hfactor hN
  intro color
  let q := (⌈log (N : ℝ)⌉₊ + 1) ^ m
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hsmall : (q : ℝ) * (extremalNumber k N : ℝ) < N := by
    calc
      _ ≤ q * (C * N * exp (-c * (log (log N)) ^ (1 + η))) := by
        gcongr; exact hbound N hN
      _ = ((q : ℝ) * C * exp (-c * (log (log N)) ^ (1 + η))) * N := by ring
      _ < 1 * (N : ℝ) := mul_lt_mul_of_pos_right hfactor hn
      _ = N := one_mul _
  obtain ⟨t, a, d, hd, hap⟩ := monochromatic_hasAP_of_extremalNumber
    (show q * extremalNumber k N < N by exact_mod_cast hsmall) color
  have ha : color a = t := by simpa using (hap 0 (by omega)).2
  exact ⟨a, d, hd, fun i hi => ⟨(hap i hi).1, (hap i hi).2.trans ha.symm⟩⟩

/-- The precise bridge from the upstream quantitative endpoint to the assigned H1. -/
theorem assigned_H1 (h : QuantitativeDensityTheorem) :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2.H1 :=
  fun k hk => all_log_powers h k 4 (by omega)

end Erdos142Coloring
