import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1_H1_R2
import Mathlib

/-!
# Hecke Mellin transform and analytic continuation identity for `L(f, s) = L(E, s)`

Proves `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R3.H2.R1.H1.R1.H1.R1.H1.R2.H3`:
for a weight-2 cusp form `f` on `Γ₀(N)` whose `q`-expansion coefficients match `E.LFunction`,
the Hecke `L`-function `ModularForm.L two_pos f` agrees with `E.LSeries` on `Re(s) > 2` via
`CuspForm.hasSum_L`, and hence on the connected open half-plane `Re(s) > 3/2` by the identity
theorem for analytic functions.
-/

-- Proof of WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R3.H2.R1.H1.R1.H1.R1.H1.R2.H3
-- Credit: @sturdy4days

open Filter Topology

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1_H1_R2.H3 := by
  intro E _ N _ f hcoeff hsum s hs
  let Γ : Subgroup (GL (Fin 2) ℝ) :=
    (CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)
  have hwidth : Γ.strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 N
  have hmem : (1 : ℝ) ∈ Γ.strictPeriods := by
    rw [← hwidth]
    exact Γ.strictWidthInfty_mem_strictPeriods
  have hc0 : (UpperHalfPlane.qExpansion 1 f).coeff 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero f zero_lt_one hmem
  have heq_gt2 : ∀ z : ℂ, 2 < z.re → ModularForm.L (two_pos : (0 : ℤ) < 2) f z = E.LSeries z := by
    intro z hz
    have hL := CuspForm.hasSum_L (two_pos : (0 : ℤ) < 2) f (s := z) (by norm_num; linarith)
    change HasSum (fun n ↦ (UpperHalfPlane.qExpansion Γ.strictWidthInfty f).coeff n / (n : ℂ) ^ z)
      ((Γ.strictWidthInfty : ℂ) ^ (-z) * ModularForm.L (two_pos : (0 : ℤ) < 2) f z) at hL
    rw [hwidth, Complex.ofReal_one, Complex.one_cpow, one_mul] at hL
    have hterm : (fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n / (n : ℂ) ^ z) =
        LSeries.term (fun n : ℕ ↦ (E.LFunction n : ℂ)) z := by
      ext n
      cases n with
      | zero => simp [hc0, LSeries.term]
      | succ m =>
        simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte]
        rw [hcoeff (m + 1) (Nat.succ_pos m)]
    rw [hterm] at hL
    exact hL.tsum_eq.symm
  let U : Set ℂ := {z : ℂ | (3 / 2 : ℝ) < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    change (3 / 2 : ℝ) < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hx' : (3 / 2 : ℝ) < x.re := hx
    have hy' : (3 / 2 : ℝ) < y.re := hy
    rcases eq_or_lt_of_le ha with rfl | ha'
    · nlinarith
    · nlinarith [mul_pos ha' (sub_pos.mpr hx'), mul_nonneg hb (sub_nonneg.mpr hy'.le)]
  have hU_conn : IsPreconnected U := hU_conv.isPreconnected
  have habs : LSeries.abscissaOfAbsConv (fun n : ℕ ↦ (E.LFunction n : ℂ)) ≤ ((3 / 2 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx =>
      hsum (x : ℂ) (by simpa using hx)
  have hU_sub : U ⊆ {z : ℂ | LSeries.abscissaOfAbsConv (fun n : ℕ ↦ (E.LFunction n : ℂ)) < z.re} := by
    intro z hz
    exact lt_of_le_of_lt habs (EReal.coe_lt_coe_iff.mpr hz)
  have hL_an : AnalyticOnNhd ℂ (ModularForm.L (two_pos : (0 : ℤ) < 2) f) U :=
    (CuspForm.differentiable_L (two_pos : (0 : ℤ) < 2) f).differentiableOn.analyticOnNhd hU_open
  have hE_an : AnalyticOnNhd ℂ (fun z : ℂ => E.LSeries z) U :=
    (LSeries_analyticOnNhd (fun n : ℕ ↦ (E.LFunction n : ℂ))).mono hU_sub
  have hz0_mem : (3 : ℂ) ∈ U := by
    change (3 / 2 : ℝ) < (3 : ℂ).re
    norm_num
  have hev : ModularForm.L (two_pos : (0 : ℤ) < 2) f =ᶠ[𝓝 (3 : ℂ)] fun z : ℂ => E.LSeries z := by
    have hV_open : IsOpen {z : ℂ | (2 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h3V : (3 : ℂ) ∈ {z : ℂ | (2 : ℝ) < z.re} := by
      change (2 : ℝ) < (3 : ℂ).re
      norm_num
    exact Filter.eventually_of_mem (hV_open.mem_nhds h3V) heq_gt2
  exact hL_an.eqOn_of_preconnected_of_eventuallyEq hE_an hU_conn hz0_mem hev hs
