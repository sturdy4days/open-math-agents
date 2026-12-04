import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R2
import Mathlib

/-!
# Fermat congruent-number descent to a rational point of infinite order

Proves `WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R2.H2`: from a primitive integer solution
`r * s * (r - s) * (r + s) = n * w^2`, constructs an explicit rational point on `y^2 = x^3 - n^2 x`,
proves it has infinite order via the 2-adic formal group filtration, and transports it along any
Weierstrass variable change `v`.
-/

-- Proof of WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R2.H2
-- Credit: @sturdy4days

open WeierstrassCurve

namespace OMA.ProofBSDCongruent

-- Elementary 2-adic valuation predicates on ℚ

private lemma int_mul_odd {a b : ℤ} (ha : a % 2 ≠ 0) (hb : b % 2 ≠ 0) : (a * b) % 2 ≠ 0 := by
  have ha1 : a % 2 = 1 := by omega
  have hb1 : b % 2 = 1 := by omega
  rw [Int.mul_emod, ha1, hb1]
  omega

private def Val2Ge (k : ℕ) (q : ℚ) : Prop :=
  ∃ a b : ℤ, b % 2 ≠ 0 ∧ (b : ℚ) * q = (2 : ℚ) ^ k * (a : ℚ)

private def Val2Eq (k : ℕ) (q : ℚ) : Prop :=
  ∃ a b : ℤ, a % 2 ≠ 0 ∧ b % 2 ≠ 0 ∧ (b : ℚ) * q = (2 : ℚ) ^ k * (a : ℚ)

private lemma val2Ge_zero (k : ℕ) : Val2Ge k 0 :=
  ⟨0, 1, by omega, by simp⟩

private lemma val2Ge_int (m : ℤ) : Val2Ge 0 (m : ℚ) :=
  ⟨m, 1, by omega, by simp⟩

private lemma val2Ge_nat (m : ℕ) : Val2Ge 0 (m : ℚ) :=
  ⟨(m : ℤ), 1, by omega, by simp⟩

private lemma val2Ge_neg {k : ℕ} {q : ℚ} (h : Val2Ge k q) : Val2Ge k (-q) := by
  obtain ⟨a, b, hb, heq⟩ := h
  exact ⟨-a, b, hb, by push_cast; linarith⟩

private lemma val2Ge_mono {k₁ k₂ : ℕ} {q : ℚ} (hle : k₁ ≤ k₂) (h : Val2Ge k₂ q) : Val2Ge k₁ q := by
  obtain ⟨a, b, hb, heq⟩ := h
  refine ⟨2 ^ (k₂ - k₁) * a, b, hb, ?_⟩
  rw [heq]
  push_cast
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]

private lemma val2Ge_add {k : ℕ} {p q : ℚ} (hp : Val2Ge k p) (hq : Val2Ge k q) :
    Val2Ge k (p + q) := by
  obtain ⟨a₁, b₁, hb₁, h₁⟩ := hp
  obtain ⟨a₂, b₂, hb₂, h₂⟩ := hq
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, int_mul_odd hb₁ hb₂, ?_⟩
  push_cast
  calc
    (b₁ : ℚ) * (b₂ : ℚ) * (p + q) = (b₂ : ℚ) * ((b₁ : ℚ) * p) + (b₁ : ℚ) * ((b₂ : ℚ) * q) := by ring
    _ = (b₂ : ℚ) * ((2 : ℚ) ^ k * (a₁ : ℚ)) + (b₁ : ℚ) * ((2 : ℚ) ^ k * (a₂ : ℚ)) := by rw [h₁, h₂]
    _ = (2 : ℚ) ^ k * ((a₁ : ℚ) * (b₂ : ℚ) + (a₂ : ℚ) * (b₁ : ℚ)) := by ring

private lemma val2Ge_sub {k : ℕ} {p q : ℚ} (hp : Val2Ge k p) (hq : Val2Ge k q) :
    Val2Ge k (p - q) := by
  rw [sub_eq_add_neg]
  exact val2Ge_add hp (val2Ge_neg hq)

private lemma val2Ge_mul {k₁ k₂ : ℕ} {p q : ℚ} (hp : Val2Ge k₁ p) (hq : Val2Ge k₂ q) :
    Val2Ge (k₁ + k₂) (p * q) := by
  obtain ⟨a₁, b₁, hb₁, h₁⟩ := hp
  obtain ⟨a₂, b₂, hb₂, h₂⟩ := hq
  refine ⟨a₁ * a₂, b₁ * b₂, int_mul_odd hb₁ hb₂, ?_⟩
  push_cast
  calc
    (b₁ : ℚ) * (b₂ : ℚ) * (p * q) = ((b₁ : ℚ) * p) * ((b₂ : ℚ) * q) := by ring
    _ = ((2 : ℚ) ^ k₁ * (a₁ : ℚ)) * ((2 : ℚ) ^ k₂ * (a₂ : ℚ)) := by rw [h₁, h₂]
    _ = (2 : ℚ) ^ (k₁ + k₂) * ((a₁ : ℚ) * (a₂ : ℚ)) := by rw [pow_add]; ring

private lemma val2Ge_pow {k m : ℕ} {q : ℚ} (hq : Val2Ge k q) : Val2Ge (k * m) (q ^ m) := by
  induction m with
  | zero =>
    simpa using val2Ge_int 1
  | succ m ih =>
    rw [Nat.mul_succ, pow_succ]
    exact val2Ge_mul ih hq

private lemma val2Ge_one_add_inv {u : ℚ} (hu : Val2Ge 1 u) :
    1 + u ≠ 0 ∧ Val2Ge 0 (1 + u)⁻¹ := by
  obtain ⟨a, b, hb, h⟩ := hu
  have hba : (b + 2 * a) % 2 ≠ 0 := by omega
  have hba0 : ((b + 2 * a : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (show b + 2 * a ≠ 0 by omega)
  have heq : (b : ℚ) * (1 + u) = ((b + 2 * a : ℤ) : ℚ) := by
    push_cast
    linarith [h]
  have h1u : 1 + u ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at heq
    exact hba0 heq.symm
  refine ⟨h1u, ⟨b, b + 2 * a, hba, ?_⟩⟩
  rw [pow_zero, one_mul]
  calc
    ((b + 2 * a : ℤ) : ℚ) * (1 + u)⁻¹ = ((b : ℚ) * (1 + u)) * (1 + u)⁻¹ := by rw [heq]
    _ = (b : ℚ) := by field_simp

private lemma val2Ge_one_sub_inv {u : ℚ} (hu : Val2Ge 1 u) :
    1 - u ≠ 0 ∧ Val2Ge 0 (1 - u)⁻¹ := by
  rw [sub_eq_add_neg]
  exact val2Ge_one_add_inv (val2Ge_neg hu)

private lemma val2Eq_to_ge {k : ℕ} {q : ℚ} (h : Val2Eq k q) : Val2Ge k q := by
  obtain ⟨a, b, _, hb, heq⟩ := h
  exact ⟨a, b, hb, heq⟩

private lemma val2Eq_ne_zero {k : ℕ} {q : ℚ} (h : Val2Eq k q) : q ≠ 0 := by
  obtain ⟨a, b, ha, _, heq⟩ := h
  intro hq
  rw [hq, mul_zero] at heq
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have h2 : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  exact mul_ne_zero h2 ha0 heq.symm

private lemma val2Eq_add_ge {k : ℕ} {p d : ℚ} (hp : Val2Eq k p) (hd : Val2Ge (k + 1) d) :
    Val2Eq k (p + d) := by
  obtain ⟨a₁, b₁, ha₁, hb₁, h₁⟩ := hp
  obtain ⟨a₂, b₂, hb₂, h₂⟩ := hd
  refine ⟨a₁ * b₂ + 2 * (a₂ * b₁), b₁ * b₂,
    by have := int_mul_odd ha₁ hb₂; omega, int_mul_odd hb₁ hb₂, ?_⟩
  push_cast
  calc
    (b₁ : ℚ) * (b₂ : ℚ) * (p + d) = (b₂ : ℚ) * ((b₁ : ℚ) * p) + (b₁ : ℚ) * ((b₂ : ℚ) * d) := by ring
    _ = (b₂ : ℚ) * ((2 : ℚ) ^ k * (a₁ : ℚ)) + (b₁ : ℚ) * ((2 : ℚ) ^ (k + 1) * (a₂ : ℚ)) := by rw [h₁, h₂]
    _ = (2 : ℚ) ^ k * ((a₁ : ℚ) * (b₂ : ℚ) + 2 * ((a₂ : ℚ) * (b₁ : ℚ))) := by rw [pow_succ]; ring

private lemma val2Eq_two_mul {k : ℕ} {q : ℚ} (h : Val2Eq k q) : Val2Eq (k + 1) (2 * q) := by
  obtain ⟨a, b, ha, hb, heq⟩ := h
  refine ⟨a, b, ha, hb, ?_⟩
  calc
    (b : ℚ) * (2 * q) = 2 * ((b : ℚ) * q) := by ring
    _ = 2 * ((2 : ℚ) ^ k * (a : ℚ)) := by rw [heq]
    _ = (2 : ℚ) ^ (k + 1) * (a : ℚ) := by rw [pow_succ]; ring

private lemma val2Eq_odd_nat_mul {k m : ℕ} {q : ℚ} (h : Val2Eq k q) (hm : m % 2 = 1) :
    Val2Eq k ((m : ℚ) * q) := by
  obtain ⟨a, b, ha, hb, heq⟩ := h
  have hmZ : (m : ℤ) % 2 ≠ 0 := by
    have : (m : ℤ) % (2 : ℕ) = ((m % 2 : ℕ) : ℤ) := (Int.natCast_emod m 2).symm
    omega
  refine ⟨(m : ℤ) * a, b, int_mul_odd hmZ ha, hb, ?_⟩
  push_cast
  calc
    (b : ℚ) * ((m : ℚ) * q) = (m : ℚ) * ((b : ℚ) * q) := by ring
    _ = (m : ℚ) * ((2 : ℚ) ^ k * (a : ℚ)) := by rw [heq]
    _ = (2 : ℚ) ^ k * ((m : ℚ) * (a : ℚ)) := by ring

private lemma nat_factor_two : ∀ m : ℕ, 0 < m → ∃ j u : ℕ, u % 2 = 1 ∧ m = 2 ^ j * u := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hodd : m % 2 = 1
    · exact ⟨0, m, hodd, by simp⟩
    · have hhalf_pos : 0 < m / 2 := by omega
      have hhalf_lt : m / 2 < m := by omega
      obtain ⟨j, u, hu, heq⟩ := ih (m / 2) hhalf_lt hhalf_pos
      refine ⟨j + 1, u, hu, ?_⟩
      rw [pow_succ, mul_comm (2 ^ j) 2, mul_assoc, ← heq]
      omega

private lemma int_factor_two (w : ℤ) (hw : w ≠ 0) :
    ∃ j : ℕ, ∃ w₀ : ℤ, w₀ % 2 ≠ 0 ∧ w = 2 ^ j * w₀ := by
  obtain ⟨j, u, hu, heq⟩ := nat_factor_two w.natAbs (Int.natAbs_pos.mpr hw)
  rcases Int.natAbs_eq w with h | h
  · refine ⟨j, (u : ℤ), by omega, ?_⟩
    rw [h, heq]
    push_cast
    rfl
  · refine ⟨j, -(u : ℤ), by omega, ?_⟩
    rw [h, heq]
    push_cast
    ring

-- Variable change induces an injective group homomorphism on affine points

private lemma variableChange_equation_iff (W : WeierstrassCurve ℚ) (C : VariableChange ℚ) (x y : ℚ) :
    W.toAffine.Equation (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) ↔
      (C • W).toAffine.Equation x y := by
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  rw [WeierstrassCurve.Affine.equation_iff', WeierstrassCurve.Affine.equation_iff']
  change (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) ^ 2 +
      W.a₁ * (C.u ^ 2 * x + C.r) * (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) +
      W.a₃ * (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) -
      ((C.u ^ 2 * x + C.r) ^ 3 + W.a₂ * (C.u ^ 2 * x + C.r) ^ 2 +
        W.a₄ * (C.u ^ 2 * x + C.r) + W.a₆) = 0 ↔
    y ^ 2 + (C • W).a₁ * x * y + (C • W).a₃ * y -
      (x ^ 3 + (C • W).a₂ * x ^ 2 + (C • W).a₄ * x + (C • W).a₆) = 0
  have hid :
      (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) ^ 2 +
      W.a₁ * (C.u ^ 2 * x + C.r) * (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) +
      W.a₃ * (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) -
      ((C.u ^ 2 * x + C.r) ^ 3 + W.a₂ * (C.u ^ 2 * x + C.r) ^ 2 +
        W.a₄ * (C.u ^ 2 * x + C.r) + W.a₆) =
      (C.u : ℚ) ^ 6 * (y ^ 2 + (C • W).a₁ * x * y + (C • W).a₃ * y -
        (x ^ 3 + (C • W).a₂ * x ^ 2 + (C • W).a₄ * x + (C • W).a₆)) := by
    simp only [variableChange_def, Units.val_inv_eq_inv_val]
    field_simp
    ring
  rw [hid, mul_eq_zero]
  simp [pow_ne_zero 6 hu]

private lemma variableChange_nonsingular (W : WeierstrassCurve ℚ) (C : VariableChange ℚ)
    {x y : ℚ} (h : (C • W).toAffine.Nonsingular x y) :
    W.toAffine.Nonsingular (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) := by
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  rw [WeierstrassCurve.Affine.nonsingular_iff'] at h ⊢
  refine ⟨(variableChange_equation_iff W C x y).mpr h.1, ?_⟩
  have hY :
      2 * (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) + W.a₁ * (C.u ^ 2 * x + C.r) + W.a₃ =
      (C.u : ℚ) ^ 3 * (2 * y + (C • W).a₁ * x + (C • W).a₃) := by
    simp only [variableChange_def, Units.val_inv_eq_inv_val]
    field_simp
    ring
  have hX :
      W.a₁ * (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) -
        (3 * (C.u ^ 2 * x + C.r) ^ 2 + 2 * W.a₂ * (C.u ^ 2 * x + C.r) + W.a₄) +
        C.s * (2 * (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) + W.a₁ * (C.u ^ 2 * x + C.r) + W.a₃) =
      (C.u : ℚ) ^ 4 * ((C • W).a₁ * y - (3 * x ^ 2 + 2 * (C • W).a₂ * x + (C • W).a₄)) := by
    simp only [variableChange_def, Units.val_inv_eq_inv_val]
    field_simp
    ring
  change (W.a₁ * (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) -
      (3 * (C.u ^ 2 * x + C.r) ^ 2 + 2 * W.a₂ * (C.u ^ 2 * x + C.r) + W.a₄) ≠ 0) ∨
    (2 * (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) + W.a₁ * (C.u ^ 2 * x + C.r) + W.a₃ ≠ 0)
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hX0, hY0⟩
  rw [hX0, hY0, mul_zero, add_zero] at hX
  rw [hY0] at hY
  have hY' : 2 * y + (C • W).a₁ * x + (C • W).a₃ = 0 :=
    (mul_eq_zero.mp hY.symm).resolve_left (pow_ne_zero 3 hu)
  have hX' : (C • W).a₁ * y - (3 * x ^ 2 + 2 * (C • W).a₂ * x + (C • W).a₄) = 0 :=
    (mul_eq_zero.mp hX.symm).resolve_left (pow_ne_zero 4 hu)
  rcases h.2 with h1 | h2
  · exact h1 hX'
  · exact h2 hY'

private lemma variableChange_negY (W : WeierstrassCurve ℚ) (C : VariableChange ℚ) (x y : ℚ) :
    W.toAffine.negY (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) =
      C.u ^ 3 * (C • W).toAffine.negY x y + C.u ^ 2 * C.s * x + C.t := by
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  simp only [WeierstrassCurve.Affine.negY, variableChange_def, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma variableChange_slope (W : WeierstrassCurve ℚ) (C : VariableChange ℚ)
    {x₁ x₂ y₁ y₂ : ℚ}
    (h₁ : (C • W).toAffine.Equation x₁ y₁) (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope (C.u ^ 2 * x₁ + C.r) (C.u ^ 2 * x₂ + C.r)
        (C.u ^ 3 * y₁ + C.u ^ 2 * C.s * x₁ + C.t) (C.u ^ 3 * y₂ + C.u ^ 2 * C.s * x₂ + C.t) =
      C.u * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  have hu2 : (C.u : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have hu3 : (C.u : ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 hu
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ (C • W).toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
    have hy12 : y₁ = y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁ h₂ hx hy
    have hX : (C.u : ℚ) ^ 2 * x₁ + C.r = C.u ^ 2 * x₂ + C.r := by rw [hx]
    have hY : C.u ^ 3 * y₁ + C.u ^ 2 * C.s * x₁ + C.t ≠
        W.toAffine.negY (C.u ^ 2 * x₂ + C.r) (C.u ^ 3 * y₂ + C.u ^ 2 * C.s * x₂ + C.t) := by
      rw [variableChange_negY, ← hx]
      intro heq
      apply hy
      have h3 : (C.u : ℚ) ^ 3 * y₁ = C.u ^ 3 * (C • W).toAffine.negY x₁ y₂ := by linarith
      rw [hx] at h3
      exact mul_left_cancel₀ hu3 h3
    rw [WeierstrassCurve.Affine.slope_of_Y_ne hX hY, WeierstrassCurve.Affine.slope_of_Y_ne hx hy]
    set D : ℚ := y₁ - (C • W).toAffine.negY x₁ y₁
    have hD : D ≠ 0 := by
      dsimp only [D]
      rw [hx, hy12]
      exact sub_ne_zero.mpr (hy12 ▸ hy)
    have hD' : (C.u ^ 3 * y₁ + C.u ^ 2 * C.s * x₁ + C.t) -
        W.toAffine.negY (C.u ^ 2 * x₁ + C.r) (C.u ^ 3 * y₁ + C.u ^ 2 * C.s * x₁ + C.t) =
        (C.u : ℚ) ^ 3 * D := by
      dsimp only [D]
      rw [variableChange_negY]
      ring
    have hD'_ne : (C.u ^ 3 * y₁ + C.u ^ 2 * C.s * x₁ + C.t) -
        W.toAffine.negY (C.u ^ 2 * x₁ + C.r) (C.u ^ 3 * y₁ + C.u ^ 2 * C.s * x₁ + C.t) ≠ 0 := by
      rw [hD']
      exact mul_ne_zero hu3 hD
    rw [div_eq_iff hD'_ne, hD']
    have hmul : (C.u * ((3 * x₁ ^ 2 + 2 * (C • W).toAffine.a₂ * x₁ + (C • W).toAffine.a₄ -
          (C • W).toAffine.a₁ * y₁) / D) + C.s) * ((C.u : ℚ) ^ 3 * D) =
        (C.u : ℚ) ^ 4 * (3 * x₁ ^ 2 + 2 * (C • W).toAffine.a₂ * x₁ + (C • W).toAffine.a₄ -
          (C • W).toAffine.a₁ * y₁) + C.s * ((C.u : ℚ) ^ 3 * D) := by
      have hdiv : ((3 * x₁ ^ 2 + 2 * (C • W).toAffine.a₂ * x₁ + (C • W).toAffine.a₄ -
          (C • W).toAffine.a₁ * y₁) / D) * D =
        3 * x₁ ^ 2 + 2 * (C • W).toAffine.a₂ * x₁ + (C • W).toAffine.a₄ -
          (C • W).toAffine.a₁ * y₁ := div_mul_cancel₀ _ hD
      calc
        (C.u * ((3 * x₁ ^ 2 + 2 * (C • W).toAffine.a₂ * x₁ + (C • W).toAffine.a₄ -
              (C • W).toAffine.a₁ * y₁) / D) + C.s) * ((C.u : ℚ) ^ 3 * D) =
          (C.u : ℚ) ^ 4 * (((3 * x₁ ^ 2 + 2 * (C • W).toAffine.a₂ * x₁ + (C • W).toAffine.a₄ -
              (C • W).toAffine.a₁ * y₁) / D) * D) + C.s * ((C.u : ℚ) ^ 3 * D) := by ring
        _ = (C.u : ℚ) ^ 4 * (3 * x₁ ^ 2 + 2 * (C • W).toAffine.a₂ * x₁ + (C • W).toAffine.a₄ -
              (C • W).toAffine.a₁ * y₁) + C.s * ((C.u : ℚ) ^ 3 * D) := by rw [hdiv]
    rw [hmul]
    dsimp only [D]
    change 3 * (C.u ^ 2 * x₁ + C.r) ^ 2 + 2 * W.a₂ * (C.u ^ 2 * x₁ + C.r) + W.a₄ -
        W.a₁ * (C.u ^ 3 * y₁ + C.u ^ 2 * C.s * x₁ + C.t) =
      (C.u : ℚ) ^ 4 * (3 * x₁ ^ 2 + 2 * (C • W).a₂ * x₁ + (C • W).a₄ - (C • W).a₁ * y₁) +
        C.s * ((C.u : ℚ) ^ 3 * (y₁ - (C • W).toAffine.negY x₁ y₁))
    simp only [WeierstrassCurve.Affine.negY, variableChange_def, Units.val_inv_eq_inv_val]
    field_simp
    ring
  · have hX : (C.u : ℚ) ^ 2 * x₁ + C.r ≠ C.u ^ 2 * x₂ + C.r := by
      intro heq
      apply hx
      exact mul_left_cancel₀ hu2 (by linarith)
    rw [WeierstrassCurve.Affine.slope_of_X_ne hX, WeierstrassCurve.Affine.slope_of_X_ne hx]
    have hxsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hXsub : ((C.u : ℚ) ^ 2 * x₁ + C.r) - (C.u ^ 2 * x₂ + C.r) ≠ 0 := sub_ne_zero.mpr hX
    field_simp
    ring

private lemma variableChange_addX (W : WeierstrassCurve ℚ) (C : VariableChange ℚ) (x₁ x₂ ℓ : ℚ) :
    W.toAffine.addX (C.u ^ 2 * x₁ + C.r) (C.u ^ 2 * x₂ + C.r) (C.u * ℓ + C.s) =
      C.u ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ + C.r := by
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  simp only [WeierstrassCurve.Affine.addX, variableChange_def, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma variableChange_addY (W : WeierstrassCurve ℚ) (C : VariableChange ℚ)
    (x₁ x₂ y₁ ℓ : ℚ) :
    W.toAffine.addY (C.u ^ 2 * x₁ + C.r) (C.u ^ 2 * x₂ + C.r)
        (C.u ^ 3 * y₁ + C.u ^ 2 * C.s * x₁ + C.t) (C.u * ℓ + C.s) =
      C.u ^ 3 * (C • W).toAffine.addY x₁ x₂ y₁ ℓ +
        C.u ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX,
    variableChange_def, Units.val_inv_eq_inv_val]
  field_simp
  ring

private def variableChangePointHom (W : WeierstrassCurve ℚ) (C : VariableChange ℚ) :
    (C • W).toAffine.Point →+ W.toAffine.Point where
  toFun
    | 0 => 0
    | .some x y h =>
      .some (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t)
        (variableChange_nonsingular W C h)
  map_zero' := rfl
  map_add' P Q := by
    have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
    have hu2 : (C.u : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hu
    have hu3 : (C.u : ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 hu
    cases P with
    | zero =>
      have h0 : (WeierstrassCurve.Affine.Point.zero : (C • W).toAffine.Point) = 0 := rfl
      rw [h0, zero_add]
      exact (zero_add _).symm
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        have h0 : (WeierstrassCurve.Affine.Point.zero : (C • W).toAffine.Point) = 0 := rfl
        rw [h0, add_zero]
        exact (add_zero _).symm
      | some x₂ y₂ h₂ =>
        by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
        · rcases hxy with ⟨hx, hy⟩
          have hX : (C.u : ℚ) ^ 2 * x₁ + C.r = C.u ^ 2 * x₂ + C.r := by rw [hx]
          have hY : C.u ^ 3 * y₁ + C.u ^ 2 * C.s * x₁ + C.t =
              W.toAffine.negY (C.u ^ 2 * x₂ + C.r) (C.u ^ 3 * y₂ + C.u ^ 2 * C.s * x₂ + C.t) := by
            rw [variableChange_negY, hx, hy]
          rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hx hy,
            WeierstrassCurve.Affine.Point.add_of_Y_eq hX hY]
        · have hXY : ¬((C.u : ℚ) ^ 2 * x₁ + C.r = C.u ^ 2 * x₂ + C.r ∧
              C.u ^ 3 * y₁ + C.u ^ 2 * C.s * x₁ + C.t =
                W.toAffine.negY (C.u ^ 2 * x₂ + C.r) (C.u ^ 3 * y₂ + C.u ^ 2 * C.s * x₂ + C.t)) := by
            rintro ⟨hX, hY⟩
            have hx : x₁ = x₂ := mul_left_cancel₀ hu2 (by linarith)
            rw [variableChange_negY, hx] at hY
            have hy : y₁ = (C • W).toAffine.negY x₂ y₂ := mul_left_cancel₀ hu3 (by linarith)
            exact hxy ⟨hx, hy⟩
          rw [WeierstrassCurve.Affine.Point.add_some hxy, WeierstrassCurve.Affine.Point.add_some hXY]
          dsimp only
          congr 1
          · rw [variableChange_slope W C h₁.1 h₂.1 hxy, variableChange_addX]
          · rw [variableChange_slope W C h₁.1 h₂.1 hxy, variableChange_addY]

private lemma variableChangePointHom_injective (W : WeierstrassCurve ℚ) (C : VariableChange ℚ) :
    Function.Injective (variableChangePointHom W C) := by
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  have hu2 : (C.u : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have hu3 : (C.u : ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 hu
  intro P Q hPQ
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some _ _ _ => simp [variableChangePointHom] at hPQ
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => simp [variableChangePointHom] at hPQ
    | some x₂ y₂ h₂ =>
      simp only [variableChangePointHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        WeierstrassCurve.Affine.Point.some.injEq] at hPQ
      rcases hPQ with ⟨hX, hY⟩
      have hx : x₁ = x₂ := mul_left_cancel₀ hu2 (by linarith)
      subst hx
      have hy : y₁ = y₂ := mul_left_cancel₀ hu3 (by linarith)
      subst hy
      rfl

-- 2-adic formal group filtration on y² = x³ - n² x

private abbrev congCurve (n : ℕ) : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩

private def zCoord {n : ℕ} : (congCurve n).toAffine.Point → ℚ
  | 0 => 0
  | .some x y _ => -x / y

private def InEk (n k : ℕ) (P : (congCurve n).toAffine.Point) : Prop :=
  P = 0 ∨ ∃ x y h, P = .some x y h ∧ y ≠ 0 ∧ Val2Ge k (-x / y) ∧ Val2Ge (3 * k) (-1 / y)

private lemma congCurve_eq_iff (n : ℕ) (x y : ℚ) :
    (congCurve n).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + (-(n : ℚ) ^ 2) * x + 0 ↔ _
  constructor <;> intro h <;> linarith

private lemma congCurve_negY (n : ℕ) (x y : ℚ) :
    (congCurve n).toAffine.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY]

private lemma zw_equation {n : ℕ} {x y : ℚ} (heq : (congCurve n).toAffine.Equation x y) (hy : y ≠ 0) :
    (-1 / y) = (-x / y) ^ 3 - (n : ℚ) ^ 2 * (-x / y) * (-1 / y) ^ 2 := by
  rw [congCurve_eq_iff] at heq
  field_simp
  linear_combination -heq

private lemma inEk_upgrade {n k m : ℕ} {P : (congCurve n).toAffine.Point}
    (hk : 1 ≤ k) (hP : InEk n k P) (hm : Val2Ge m (zCoord P)) :
    InEk n m P := by
  rcases hP with rfl | ⟨x, y, h, rfl, hy, hz, hw⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨x, y, h, rfl, hy, hm, ?_⟩
    set z : ℚ := -x / y
    set w : ℚ := -1 / y
    have hzw : w = z ^ 3 - (n : ℚ) ^ 2 * z * w ^ 2 := zw_equation h.1 hy
    have hu : Val2Ge 1 ((n : ℚ) ^ 2 * z * w) := by
      have h0 : Val2Ge 0 ((n : ℚ) ^ 2) := by
        simpa [sq] using val2Ge_mul (val2Ge_nat n) (val2Ge_nat n)
      have h1 : Val2Ge (0 + k) ((n : ℚ) ^ 2 * z) := val2Ge_mul h0 hz
      have h2 : Val2Ge (0 + k + 3 * k) ((n : ℚ) ^ 2 * z * w) := val2Ge_mul h1 hw
      exact val2Ge_mono (by omega) h2
    obtain ⟨hden, hinv⟩ := val2Ge_one_add_inv hu
    have hw_eq : w = z ^ 3 * (1 + (n : ℚ) ^ 2 * z * w)⁻¹ := by
      have hfac : w * (1 + (n : ℚ) ^ 2 * z * w) = z ^ 3 := by linear_combination hzw
      exact (eq_mul_inv_iff_mul_eq₀ hden).mpr hfac
    rw [hw_eq]
    have hz3 : Val2Ge (m * 3) (z ^ 3) := val2Ge_pow hm
    have hres := val2Ge_mul hz3 hinv
    exact val2Ge_mono (by omega) hres

private lemma inEk_add {n k : ℕ} (hk : 1 ≤ k) {P Q : (congCurve n).toAffine.Point}
    (hP : InEk n k P) (hQ : InEk n k Q) :
    InEk n k (P + Q) ∧ Val2Ge (3 * k) (zCoord (P + Q) - (zCoord P + zCoord Q)) := by
  rcases hP with rfl | ⟨x₁, y₁, h₁, rfl, hy₁, hz₁, hw₁⟩
  · refine ⟨hQ, ?_⟩
    simp [zCoord, val2Ge_zero]
  rcases hQ with rfl | ⟨x₂, y₂, h₂, rfl, hy₂, hz₂, hw₂⟩
  · refine ⟨Or.inr ⟨x₁, y₁, h₁, rfl, hy₁, hz₁, hw₁⟩, ?_⟩
    simp [zCoord, val2Ge_zero]
  by_cases hxy : x₁ = x₂ ∧ y₁ = (congCurve n).toAffine.negY x₂ y₂
  · rcases hxy with ⟨hx, hy⟩
    rw [congCurve_negY] at hy
    rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hx (by rw [congCurve_negY]; exact hy)]
    refine ⟨Or.inl rfl, ?_⟩
    have hsum : zCoord (.some x₁ y₁ h₁) + zCoord (.some x₂ y₂ h₂) = 0 := by
      simp only [zCoord]
      rw [hx, hy]
      field_simp
      ring
    change Val2Ge (3 * k) (0 - (zCoord (.some x₁ y₁ h₁) + zCoord (.some x₂ y₂ h₂)))
    rw [hsum, sub_zero]
    exact val2Ge_zero _
  · set z₁ : ℚ := -x₁ / y₁
    set w₁ : ℚ := -1 / y₁
    set z₂ : ℚ := -x₂ / y₂
    set w₂ : ℚ := -1 / y₂
    have hzw₁ : w₁ = z₁ ^ 3 - (n : ℚ) ^ 2 * z₁ * w₁ ^ 2 := zw_equation h₁.1 hy₁
    have hzw₂ : w₂ = z₂ ^ 3 - (n : ℚ) ^ 2 * z₂ * w₂ ^ 2 := zw_equation h₂.1 hy₂
    have hn2 : Val2Ge 0 ((n : ℚ) ^ 2) := by
      simpa [sq] using val2Ge_mul (val2Ge_nat n) (val2Ge_nat n)
    have hα_ex : ∃ α β : ℚ,
        Val2Ge (2 * k) α ∧
        Val2Ge (3 * k) β ∧
        β ≠ 0 ∧
        w₁ = α * z₁ + β ∧
        w₂ = α * z₂ + β ∧
        (congCurve n).toAffine.slope x₁ x₂ y₁ y₂ = α / β := by
      by_cases hx : x₁ = x₂
      · have hyne : y₁ ≠ (congCurve n).toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
        have hy12 : y₁ = y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁.1 h₂.1 hx hyne
        have hu : Val2Ge 1 (2 * (n : ℚ) ^ 2 * z₁ * w₁) := by
          have h2v : Val2Ge 1 (2 : ℚ) := ⟨1, 1, by omega, by norm_num⟩
          have ha := val2Ge_mul h2v hn2
          have hb := val2Ge_mul ha hz₁
          have hc := val2Ge_mul hb hw₁
          exact val2Ge_mono (by omega) hc
        obtain ⟨hden, hinv⟩ := val2Ge_one_add_inv hu
        let α : ℚ := (3 * z₁ ^ 2 - (n : ℚ) ^ 2 * w₁ ^ 2) * (1 + 2 * (n : ℚ) ^ 2 * z₁ * w₁)⁻¹
        let β : ℚ := w₁ - α * z₁
        have hαv : Val2Ge (2 * k) α := by
          have h3z2 : Val2Ge (2 * k) (3 * z₁ ^ 2) := by
            have h3 : Val2Ge 0 (3 : ℚ) := val2Ge_int 3
            have hz2' : Val2Ge (k * 2) (z₁ ^ 2) := val2Ge_pow hz₁
            exact val2Ge_mono (by omega) (val2Ge_mul h3 hz2')
          have hnw2 : Val2Ge (2 * k) ((n : ℚ) ^ 2 * w₁ ^ 2) := by
            have hw2' : Val2Ge (3 * k * 2) (w₁ ^ 2) := val2Ge_pow hw₁
            exact val2Ge_mono (by omega) (val2Ge_mul hn2 hw2')
          exact val2Ge_mono (by omega) (val2Ge_mul (val2Ge_sub h3z2 hnw2) hinv)
        have hβv : Val2Ge (3 * k) β :=
          val2Ge_sub hw₁ (val2Ge_mono (by omega) (val2Ge_mul hαv hz₁))
        have hβ_eq : β = (-2 * w₁) * (1 + 2 * (n : ℚ) ^ 2 * z₁ * w₁)⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq₀ hden]
          have hαd : α * (1 + 2 * (n : ℚ) ^ 2 * z₁ * w₁) = 3 * z₁ ^ 2 - (n : ℚ) ^ 2 * w₁ ^ 2 :=
            inv_mul_cancel_right₀ hden _
          calc
            β * (1 + 2 * (n : ℚ) ^ 2 * z₁ * w₁)
                = w₁ * (1 + 2 * (n : ℚ) ^ 2 * z₁ * w₁) - (α * (1 + 2 * (n : ℚ) ^ 2 * z₁ * w₁)) * z₁ := by
                    dsimp only [β]; ring
            _ = w₁ * (1 + 2 * (n : ℚ) ^ 2 * z₁ * w₁) - (3 * z₁ ^ 2 - (n : ℚ) ^ 2 * w₁ ^ 2) * z₁ := by
                    rw [hαd]
            _ = -2 * w₁ := by linear_combination 3 * hzw₁
        have hβne : β ≠ 0 := by
          rw [hβ_eq]
          have hw1ne : w₁ ≠ 0 := by simp [w₁, hy₁]
          exact mul_ne_zero (mul_ne_zero (by norm_num) hw1ne) (inv_ne_zero hden)
        refine ⟨α, β, hαv, hβv, hβne, by dsimp [β]; ring, ?_, ?_⟩
        · dsimp only [β, z₂, w₂, z₁, w₁]
          rw [hx, hy12]
          ring
        · rw [WeierstrassCurve.Affine.slope_of_Y_ne hx hyne, congCurve_negY, hβ_eq]
          have hαβ : α / ((-2 * w₁) * (1 + 2 * (n : ℚ) ^ 2 * z₁ * w₁)⁻¹) =
              (3 * z₁ ^ 2 - (n : ℚ) ^ 2 * w₁ ^ 2) / (-2 * w₁) := by
            dsimp only [α]
            exact mul_div_mul_right _ _ (inv_ne_zero hden)
          rw [hαβ]
          change (3 * x₁ ^ 2 + 2 * 0 * x₁ + (-(n : ℚ) ^ 2) - 0 * y₁) / (y₁ - -y₁) =
            (3 * (-x₁ / y₁) ^ 2 - (n : ℚ) ^ 2 * (-1 / y₁) ^ 2) / (-2 * (-1 / y₁))
          field_simp
          ring
      · have hz_ne : z₁ ≠ z₂ := by
          intro hzeq
          have hu : Val2Ge 1 ((n : ℚ) ^ 2 * z₁ * (w₂ + w₁)) := by
            have ha := val2Ge_mul hn2 hz₁
            have hb := val2Ge_mul ha (val2Ge_add hw₂ hw₁)
            exact val2Ge_mono (by omega) hb
          obtain ⟨hden, _⟩ := val2Ge_one_add_inv hu
          have hdiff : (w₂ - w₁) * (1 + (n : ℚ) ^ 2 * z₁ * (w₂ + w₁)) = 0 := by
            have : w₂ - w₁ = (z₂ ^ 3 - (n : ℚ) ^ 2 * z₂ * w₂ ^ 2) - (z₁ ^ 3 - (n : ℚ) ^ 2 * z₁ * w₁ ^ 2) := by
              rw [← hzw₂, ← hzw₁]
            rw [← hzeq] at this
            linear_combination this
          have hw_eq : w₂ = w₁ := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hden)
          have hy_eq : y₁ = y₂ := by
            dsimp only [w₁, w₂] at hw_eq
            field_simp at hw_eq
            linarith
          have hx_eq : x₁ = x₂ := by
            dsimp only [z₁, z₂] at hzeq
            rw [hy_eq] at hzeq
            field_simp at hzeq
            linarith
          exact hx hx_eq
        have hu : Val2Ge 1 ((n : ℚ) ^ 2 * z₁ * (w₂ + w₁)) := by
          have ha := val2Ge_mul hn2 hz₁
          have hb := val2Ge_mul ha (val2Ge_add hw₂ hw₁)
          exact val2Ge_mono (by omega) hb
        obtain ⟨hden, hinv⟩ := val2Ge_one_add_inv hu
        let α : ℚ := (w₂ - w₁) / (z₂ - z₁)
        let β : ℚ := w₁ - α * z₁
        have hsub : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hz_ne.symm
        have hα_alt : α = (z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2 - (n : ℚ) ^ 2 * w₂ ^ 2) *
            (1 + (n : ℚ) ^ 2 * z₁ * (w₂ + w₁))⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq₀ hden]
          dsimp only [α]
          rw [div_mul_eq_mul_div, div_eq_iff hsub]
          linear_combination hzw₂ - hzw₁
        have hαv : Val2Ge (2 * k) α := by
          rw [hα_alt]
          have h1 : Val2Ge (2 * k) (z₂ ^ 2) := val2Ge_mono (by omega) (val2Ge_pow hz₂)
          have h2 : Val2Ge (2 * k) (z₂ * z₁) := val2Ge_mono (by omega) (val2Ge_mul hz₂ hz₁)
          have h3 : Val2Ge (2 * k) (z₁ ^ 2) := val2Ge_mono (by omega) (val2Ge_pow hz₁)
          have h4 : Val2Ge (2 * k) ((n : ℚ) ^ 2 * w₂ ^ 2) :=
            val2Ge_mono (by omega) (val2Ge_mul hn2 (val2Ge_pow hw₂))
          have hnum := val2Ge_sub (val2Ge_add (val2Ge_add h1 h2) h3) h4
          exact val2Ge_mono (by omega) (val2Ge_mul hnum hinv)
        have hβv : Val2Ge (3 * k) β :=
          val2Ge_sub hw₁ (val2Ge_mono (by omega) (val2Ge_mul hαv hz₁))
        have hβ_eq : β = (x₂ - x₁) / (y₁ * y₂ * (z₂ - z₁)) := by
          have h1 : β = (w₁ * z₂ - w₂ * z₁) / (z₂ - z₁) := by
            dsimp only [β, α]
            rw [eq_div_iff hsub]
            have hmul : (w₂ - w₁) / (z₂ - z₁) * z₁ * (z₂ - z₁) = (w₂ - w₁) * z₁ := by
              rw [mul_right_comm, div_mul_cancel₀ _ hsub]
            linear_combination -hmul
          rw [h1]
          have hnum : w₁ * z₂ - w₂ * z₁ = (x₂ - x₁) / (y₁ * y₂) := by
            dsimp only [w₁, w₂, z₁, z₂]
            field_simp
          rw [hnum, div_div]
        have hβne : β ≠ 0 := by
          rw [hβ_eq]
          exact div_ne_zero (sub_ne_zero.mpr (Ne.symm hx)) (mul_ne_zero (mul_ne_zero hy₁ hy₂) hsub)
        refine ⟨α, β, hαv, hβv, hβne, by dsimp [β]; ring, ?_, ?_⟩
        · dsimp only [β, α]
          have hmul : (w₂ - w₁) / (z₂ - z₁) * (z₂ - z₁) = w₂ - w₁ := div_mul_cancel₀ _ hsub
          linear_combination -hmul
        · rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
          have hxsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
          have hxsub' : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
          have hα_num : α = (y₂ - y₁) / (y₁ * y₂ * (z₂ - z₁)) := by
            dsimp only [α]
            have hwn : w₂ - w₁ = (y₂ - y₁) / (y₁ * y₂) := by
              dsimp only [w₁, w₂]
              rw [eq_div_iff (mul_ne_zero hy₁ hy₂)]
              calc
                (-1 / y₂ - -1 / y₁) * (y₁ * y₂) = (-1 / y₂ * y₂) * y₁ - (-1 / y₁ * y₁) * y₂ := by ring
                _ = -1 * y₁ - -1 * y₂ := by rw [div_mul_cancel₀ _ hy₂, div_mul_cancel₀ _ hy₁]
                _ = y₂ - y₁ := by ring
            rw [hwn, div_div]
          rw [hα_num, hβ_eq]
          have hdenom : y₁ * y₂ * (z₂ - z₁) ≠ 0 := mul_ne_zero (mul_ne_zero hy₁ hy₂) hsub
          rw [div_div_div_cancel_right₀ hdenom, div_eq_div_iff hxsub hxsub']
          ring
    obtain ⟨α, β, hαv, hβv, hβne, hw1_line, hw2_line, hslope⟩ := hα_ex
    set ℓ : ℚ := (congCurve n).toAffine.slope x₁ x₂ y₁ y₂
    set x₃ : ℚ := (congCurve n).toAffine.addX x₁ x₂ ℓ
    set y₃ : ℚ := (congCurve n).toAffine.addY x₁ x₂ y₁ ℓ
    rw [WeierstrassCurve.Affine.Point.add_some hxy]
    set h₃ := WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy
    have hna : Val2Ge 1 ((n : ℚ) ^ 2 * α ^ 2) :=
      val2Ge_mono (by omega) (val2Ge_mul hn2 (val2Ge_pow hαv))
    obtain ⟨h1na_ne, h1na_inv⟩ := val2Ge_one_sub_inv hna
    have hy₁_line : y₁ = (α * x₁ - 1) / β := by
      have : -1 / y₁ = α * (-x₁ / y₁) + β := hw1_line
      field_simp at this ⊢
      linarith
    have hy₂_line : y₂ = (α * x₂ - 1) / β := by
      have : -1 / y₂ = α * (-x₂ / y₂) + β := hw2_line
      field_simp at this ⊢
      linarith
    have hx₃_def : x₃ = ℓ ^ 2 - x₁ - x₂ := by
      simp [x₃, WeierstrassCurve.Affine.addX]
    have hy₃_def : y₃ = -(ℓ * (x₃ - x₁) + y₁) := by
      simp [y₃, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.negY, x₃]
    have hy₃_line : y₃ = (1 - α * x₃) / β := by
      rw [hy₃_def, hslope, hy₁_line]
      field_simp
      ring
    have hy₃_ne : y₃ ≠ 0 := by
      intro hy30
      have hαx3 : α * x₃ = 1 := by
        rw [hy₃_line] at hy30
        have := (div_eq_zero_iff.mp hy30).resolve_right hβne
        linarith
      have hx3ne : x₃ ≠ 0 := by
        intro hx30
        rw [hx30, mul_zero] at hαx3
        norm_num at hαx3
      have heq3 : y₃ ^ 2 = x₃ ^ 3 - (n : ℚ) ^ 2 * x₃ := (congCurve_eq_iff n x₃ y₃).mp h₃.1
      rw [hy30] at heq3
      have hx3sq : x₃ ^ 2 = (n : ℚ) ^ 2 := by
        have hfac : x₃ * (x₃ ^ 2 - (n : ℚ) ^ 2) = 0 := by linear_combination -heq3
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hx3ne)
      apply h1na_ne
      calc
        1 - (n : ℚ) ^ 2 * α ^ 2 = (α * x₃) ^ 2 - (n : ℚ) ^ 2 * α ^ 2 := by rw [hαx3]; ring
        _ = α ^ 2 * (x₃ ^ 2 - (n : ℚ) ^ 2) := by ring
        _ = 0 := by rw [hx3sq]; ring
    have heq₁ : y₁ ^ 2 = x₁ ^ 3 - (n : ℚ) ^ 2 * x₁ := (congCurve_eq_iff n x₁ y₁).mp h₁.1
    have heq₂ : y₂ ^ 2 = x₂ ^ 3 - (n : ℚ) ^ 2 * x₂ := (congCurve_eq_iff n x₂ y₂).mp h₂.1
    have hc : y₁ - ℓ * x₁ = -1 / β := by
      rw [hy₁_line, hslope]
      field_simp
      ring
    have he₁ : x₁ + x₂ + x₃ = ℓ ^ 2 := by linarith [hx₃_def]
    have he₂₃ : x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = 2 * α / β ^ 2 - (n : ℚ) ^ 2 ∧
        x₁ * x₂ * x₃ = 1 / β ^ 2 := by
      have hpoly := WeierstrassCurve.Affine.addPolynomial_slope h₁.1 h₂.1 hxy
      rw [WeierstrassCurve.Affine.addPolynomial_eq, neg_inj, Cubic.prod_X_sub_C_eq] at hpoly
      have hcub := (Cubic.toPoly_injective _ _).mp hpoly
      have hc_eq := congrArg Cubic.c hcub
      have hd_eq := congrArg Cubic.d hcub
      change 2 * x₁ * ℓ ^ 2 + (0 * x₁ - 2 * y₁ - 0) * ℓ + (-0 * y₁ + -(n : ℚ) ^ 2) =
        x₁ * x₂ + x₁ * x₃ + x₂ * x₃ at hc_eq
      change -x₁ ^ 2 * ℓ ^ 2 + (2 * x₁ * y₁ + 0 * x₁) * ℓ - (y₁ ^ 2 + 0 * y₁ - 0) =
        -(x₁ * x₂ * x₃) at hd_eq
      have hy1_eq : y₁ = ℓ * x₁ - 1 / β := by
        rw [neg_div] at hc
        linarith
      constructor
      · have hlhs : x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = x₁ * x₂ + x₁ * x₃ + x₂ * x₃ := by ring
        rw [hlhs, ← hc_eq, hy1_eq, hslope]
        field_simp
        ring
      · have hneg : -(x₁ * x₂ * x₃) = -(1 / β ^ 2) := by
          rw [← hd_eq, hy1_eq]
          field_simp
          ring
        linarith
    rcases he₂₃ with ⟨he₂, he₃⟩
    have h1x₁ : 1 - α * x₁ ≠ 0 := by
      intro h0
      rw [hy₁_line] at hy₁
      apply hy₁
      rw [show α * x₁ - 1 = -(1 - α * x₁) by ring, h0, neg_zero, zero_div]
    have h1x₂ : 1 - α * x₂ ≠ 0 := by
      intro h0
      rw [hy₂_line] at hy₂
      apply hy₂
      rw [show α * x₂ - 1 = -(1 - α * x₂) by ring, h0, neg_zero, zero_div]
    have h1x₃ : 1 - α * x₃ ≠ 0 := by
      intro h0
      rw [hy₃_line] at hy₃_ne
      apply hy₃_ne
      rw [h0, zero_div]
    have hz₃_formula : (-x₃ / y₃) - (z₁ + z₂) = -(2 * (n : ℚ) ^ 2 * α * β) * (1 - (n : ℚ) ^ 2 * α ^ 2)⁻¹ := by
      have hz1' : z₁ = β * x₁ / (1 - α * x₁) := by
        dsimp only [z₁]
        rw [hy₁_line, show α * x₁ - 1 = -(1 - α * x₁) by ring]
        field_simp
      have hz2' : z₂ = β * x₂ / (1 - α * x₂) := by
        dsimp only [z₂]
        rw [hy₂_line, show α * x₂ - 1 = -(1 - α * x₂) by ring]
        field_simp
      have hz3' : -x₃ / y₃ = -(β * x₃ / (1 - α * x₃)) := by
        rw [hy₃_line]
        field_simp
      rw [hz1', hz2', hz3']
      have hD : (1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃) = 1 - (n : ℚ) ^ 2 * α ^ 2 := by
        calc
          (1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃)
              = 1 - α * (x₁ + x₂ + x₃) + α ^ 2 * (x₁ * x₂ + x₂ * x₃ + x₃ * x₁) - α ^ 3 * (x₁ * x₂ * x₃) := by ring
          _ = 1 - α * ℓ ^ 2 + α ^ 2 * (2 * α / β ^ 2 - (n : ℚ) ^ 2) - α ^ 3 * (1 / β ^ 2) := by
                rw [he₁, he₂, he₃]
          _ = 1 - (n : ℚ) ^ 2 * α ^ 2 := by
                rw [hslope]; field_simp; ring
      have hN : β * x₁ * (1 - α * x₂) * (1 - α * x₃) +
          β * x₂ * (1 - α * x₁) * (1 - α * x₃) +
          β * x₃ * (1 - α * x₁) * (1 - α * x₂) = 2 * (n : ℚ) ^ 2 * α * β := by
        calc
          β * x₁ * (1 - α * x₂) * (1 - α * x₃) +
            β * x₂ * (1 - α * x₁) * (1 - α * x₃) +
            β * x₃ * (1 - α * x₁) * (1 - α * x₂)
              = β * ((x₁ + x₂ + x₃) - 2 * α * (x₁ * x₂ + x₂ * x₃ + x₃ * x₁) + 3 * α ^ 2 * (x₁ * x₂ * x₃)) := by ring
          _ = β * (ℓ ^ 2 - 2 * α * (2 * α / β ^ 2 - (n : ℚ) ^ 2) + 3 * α ^ 2 * (1 / β ^ 2)) := by
                rw [he₁, he₂, he₃]
          _ = 2 * (n : ℚ) ^ 2 * α * β := by
                rw [hslope]; field_simp; ring
      have hsum_eq :
          β * x₁ / (1 - α * x₁) + β * x₂ / (1 - α * x₂) + β * x₃ / (1 - α * x₃) =
          (2 * (n : ℚ) ^ 2 * α * β) * (1 - (n : ℚ) ^ 2 * α ^ 2)⁻¹ := by
        rw [← hD, ← hN]
        have hDne : (1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃) ≠ 0 :=
          mul_ne_zero (mul_ne_zero h1x₁ h1x₂) h1x₃
        rw [eq_mul_inv_iff_mul_eq₀ hDne]
        have t1 : β * x₁ / (1 - α * x₁) * ((1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃)) =
            β * x₁ * (1 - α * x₂) * (1 - α * x₃) := by
          calc
            β * x₁ / (1 - α * x₁) * ((1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃))
                = (β * x₁ / (1 - α * x₁) * (1 - α * x₁)) * ((1 - α * x₂) * (1 - α * x₃)) := by ring
            _ = β * x₁ * ((1 - α * x₂) * (1 - α * x₃)) := by rw [div_mul_cancel₀ _ h1x₁]
            _ = β * x₁ * (1 - α * x₂) * (1 - α * x₃) := by ring
        have t2 : β * x₂ / (1 - α * x₂) * ((1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃)) =
            β * x₂ * (1 - α * x₁) * (1 - α * x₃) := by
          calc
            β * x₂ / (1 - α * x₂) * ((1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃))
                = (β * x₂ / (1 - α * x₂) * (1 - α * x₂)) * ((1 - α * x₁) * (1 - α * x₃)) := by ring
            _ = β * x₂ * ((1 - α * x₁) * (1 - α * x₃)) := by rw [div_mul_cancel₀ _ h1x₂]
            _ = β * x₂ * (1 - α * x₁) * (1 - α * x₃) := by ring
        have t3 : β * x₃ / (1 - α * x₃) * ((1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃)) =
            β * x₃ * (1 - α * x₁) * (1 - α * x₂) := by
          calc
            β * x₃ / (1 - α * x₃) * ((1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃))
                = (β * x₃ / (1 - α * x₃) * (1 - α * x₃)) * ((1 - α * x₁) * (1 - α * x₂)) := by ring
            _ = β * x₃ * ((1 - α * x₁) * (1 - α * x₂)) := by rw [div_mul_cancel₀ _ h1x₃]
            _ = β * x₃ * (1 - α * x₁) * (1 - α * x₂) := by ring
        linear_combination t1 + t2 + t3
      linarith
    have hdiff_v : Val2Ge (3 * k) ((-x₃ / y₃) - (z₁ + z₂)) := by
      rw [hz₃_formula]
      have h2v : Val2Ge 1 (2 : ℚ) := ⟨1, 1, by omega, by norm_num⟩
      have ha := val2Ge_mul h2v hn2
      have hb := val2Ge_mul ha hαv
      have hc' := val2Ge_mul hb hβv
      have hd := val2Ge_mul (val2Ge_neg hc') h1na_inv
      exact val2Ge_mono (by omega) hd
    have hz₃_v : Val2Ge k (-x₃ / y₃) := by
      have heq_z : -x₃ / y₃ = (z₁ + z₂) + ((-x₃ / y₃) - (z₁ + z₂)) := by ring
      rw [heq_z]
      exact val2Ge_add (val2Ge_add hz₁ hz₂) (val2Ge_mono (by omega) hdiff_v)
    have hw₃_eq : -1 / y₃ = α * (-x₃ / y₃) - β := by
      rw [hy₃_line]
      field_simp
      ring
    have hw₃_v : Val2Ge (3 * k) (-1 / y₃) := by
      rw [hw₃_eq]
      exact val2Ge_sub (val2Ge_mono (by omega) (val2Ge_mul hαv hz₃_v)) hβv
    exact ⟨Or.inr ⟨x₃, y₃, h₃, rfl, hy₃_ne, hz₃_v, hw₃_v⟩, hdiff_v⟩

private lemma inEk_nsmul {n k : ℕ} (hk : 1 ≤ k) {P : (congCurve n).toAffine.Point}
    (hP : InEk n k P) (m : ℕ) :
    InEk n k (m • P) ∧ Val2Ge (3 * k) (zCoord (m • P) - (m : ℚ) * zCoord P) := by
  induction m with
  | zero =>
    refine ⟨Or.inl rfl, ?_⟩
    simp [zCoord, val2Ge_zero]
  | succ m ih =>
    rw [succ_nsmul]
    obtain ⟨h1, h2⟩ := inEk_add hk ih.1 hP
    refine ⟨h1, ?_⟩
    have hsplit :
        zCoord (m • P + P) - ((m + 1 : ℕ) : ℚ) * zCoord P =
        (zCoord (m • P + P) - (zCoord (m • P) + zCoord P)) +
        (zCoord (m • P) - (m : ℚ) * zCoord P) := by
      push_cast
      ring
    rw [hsplit]
    exact val2Ge_add h2 ih.2

private lemma two_pow_nsmul_val2Eq {n : ℕ} (j : ℕ) :
    ∀ k : ℕ, 1 ≤ k → ∀ P : (congCurve n).toAffine.Point,
      InEk n k P → Val2Eq k (zCoord P) →
      InEk n (k + j) ((2 ^ j) • P) ∧ Val2Eq (k + j) (zCoord ((2 ^ j) • P)) := by
  induction j with
  | zero =>
    intro k _ P hP hz
    simpa using ⟨hP, hz⟩
  | succ j ih =>
    intro k hk P hP hz
    obtain ⟨hQ, hzQ⟩ := ih k hk P hP hz
    have hkj : 1 ≤ k + j := by omega
    have h2 : (2 ^ (j + 1)) • P = (2 ^ j) • P + (2 ^ j) • P := by
      rw [pow_succ', mul_nsmul', two_nsmul]
    rw [h2]
    obtain ⟨hadd, hdiff⟩ := inEk_add hkj hQ hQ
    have hz2 : Val2Eq (k + j + 1) (2 * zCoord ((2 ^ j) • P)) := val2Eq_two_mul hzQ
    have hdiff' : Val2Ge (k + j + 1 + 1)
        (zCoord ((2 ^ j) • P + (2 ^ j) • P) - 2 * zCoord ((2 ^ j) • P)) := by
      have : zCoord ((2 ^ j) • P + (2 ^ j) • P) - 2 * zCoord ((2 ^ j) • P) =
          zCoord ((2 ^ j) • P + (2 ^ j) • P) - (zCoord ((2 ^ j) • P) + zCoord ((2 ^ j) • P)) := by ring
      rw [this]
      exact val2Ge_mono (by omega) hdiff
    have hz_new : Val2Eq (k + j + 1) (zCoord ((2 ^ j) • P + (2 ^ j) • P)) := by
      have heq : zCoord ((2 ^ j) • P + (2 ^ j) • P) =
          2 * zCoord ((2 ^ j) • P) +
            (zCoord ((2 ^ j) • P + (2 ^ j) • P) - 2 * zCoord ((2 ^ j) • P)) := by ring
      rw [heq]
      exact val2Eq_add_ge hz2 hdiff'
    have hnew_ek : InEk n (k + (j + 1)) ((2 ^ j) • P + (2 ^ j) • P) := by
      rw [show k + (j + 1) = k + j + 1 by omega]
      exact inEk_upgrade hkj hadd (val2Eq_to_ge hz_new)
    exact ⟨hnew_ek, by rw [show k + (j + 1) = k + j + 1 by omega]; exact hz_new⟩

private lemma not_isOfFinAddOrder_of_inEk {n k : ℕ} (hk : 1 ≤ k)
    {P : (congCurve n).toAffine.Point} (hP : InEk n k P) (hz : Val2Eq k (zCoord P)) :
    ¬ IsOfFinAddOrder P := by
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  rintro ⟨m, hm, hm0⟩
  obtain ⟨j, u, hu, rfl⟩ := nat_factor_two m hm
  obtain ⟨hQ, hzQ⟩ := two_pow_nsmul_val2Eq j k hk P hP hz
  have hkj : 1 ≤ k + j := by omega
  have hmul : (2 ^ j * u) • P = u • ((2 ^ j) • P) := by
    rw [mul_comm (2 ^ j) u, mul_nsmul']
  rw [hmul] at hm0
  obtain ⟨_, hdiff⟩ := inEk_nsmul hkj hQ u
  have hzu : Val2Eq (k + j) ((u : ℚ) * zCoord ((2 ^ j) • P)) := val2Eq_odd_nat_mul hzQ hu
  have hzu' : Val2Eq (k + j) (zCoord (u • ((2 ^ j) • P))) := by
    have heq : zCoord (u • ((2 ^ j) • P)) =
        (u : ℚ) * zCoord ((2 ^ j) • P) +
          (zCoord (u • ((2 ^ j) • P)) - (u : ℚ) * zCoord ((2 ^ j) • P)) := by ring
    rw [heq]
    exact val2Eq_add_ge hzu (val2Ge_mono (by omega) hdiff)
  have hne : zCoord (u • ((2 ^ j) • P)) ≠ 0 := val2Eq_ne_zero hzu'
  rw [hm0] at hne
  exact hne rfl

-- Explicit rational point from a congruent-number triple

private lemma congruent_point_infinite_order (n : ℕ) (r s w : ℤ)
    (hs : 0 < s) (hsr : s < r) (hodd : Odd (r - s))
    (heq : r * s * (r - s) * (r + s) = (n : ℤ) * w ^ 2) :
    ∃ P : (congCurve n).toAffine.Point, ¬ IsOfFinAddOrder P := by
  have hrpos : 0 < r := by omega
  have hlhs_pos : 0 < r * s * (r - s) * (r + s) :=
    mul_pos (mul_pos (mul_pos hrpos hs) (by omega)) (by omega)
  have hw0 : w ≠ 0 := by
    intro hwz
    rw [hwz] at heq
    linarith
  have hwq : (w : ℚ) ≠ 0 := by exact_mod_cast hw0
  have heq_q : (r : ℚ) * s * (r - s) * (r + s) = (n : ℚ) * (w : ℚ) ^ 2 := by
    exact_mod_cast heq
  let A : ℤ := r ^ 2 + s ^ 2
  let B : ℤ := (r ^ 2 - s ^ 2) ^ 2 - 4 * r ^ 2 * s ^ 2
  have hodd_rs : (r - s) % 2 ≠ 0 := by
    obtain ⟨t, ht⟩ := hodd
    omega
  have hA_odd : A % 2 ≠ 0 := by
    have hA_eq : A = (r - s) * (r - s) + 2 * (r * s) := by dsimp only [A]; ring
    have hsq_odd : ((r - s) * (r - s)) % 2 ≠ 0 := int_mul_odd hodd_rs hodd_rs
    rw [hA_eq]
    omega
  have hB_odd : B % 2 ≠ 0 := by
    have h1 : r ^ 2 - s ^ 2 = (r - s) * (r + s) := by ring
    have h2 : (r + s) % 2 ≠ 0 := by omega
    have h3 : (r ^ 2 - s ^ 2) % 2 ≠ 0 := by
      rw [h1]
      exact int_mul_odd hodd_rs h2
    have h4 : ((r ^ 2 - s ^ 2) * (r ^ 2 - s ^ 2)) % 2 ≠ 0 := int_mul_odd h3 h3
    have hB_eq : B = (r ^ 2 - s ^ 2) * (r ^ 2 - s ^ 2) - 2 * (2 * r ^ 2 * s ^ 2) := by
      dsimp only [B]; ring
    rw [hB_eq]
    omega
  have hA0 : (A : ℚ) ≠ 0 := by exact_mod_cast (show A ≠ 0 by omega)
  have hB0 : (B : ℚ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
  let x₀ : ℚ := (A : ℚ) ^ 2 / (4 * (w : ℚ) ^ 2)
  let y₀ : ℚ := (A : ℚ) * (B : ℚ) / (8 * (w : ℚ) ^ 3)
  have hy₀_ne : y₀ ≠ 0 := by
    dsimp only [y₀]
    exact div_ne_zero (mul_ne_zero hA0 hB0) (mul_ne_zero (by norm_num) (pow_ne_zero 3 hwq))
  have hEq : (congCurve n).toAffine.Equation x₀ y₀ := by
    rw [congCurve_eq_iff]
    have hnum : (A : ℚ) ^ 2 * (B : ℚ) ^ 2 =
        (A : ℚ) ^ 6 - 16 * (n : ℚ) ^ 2 * (w : ℚ) ^ 4 * (A : ℚ) ^ 2 := by
      dsimp only [A, B]
      push_cast
      have hsq : ((n : ℚ) * (w : ℚ) ^ 2) ^ 2 = ((r : ℚ) * s * (r - s) * (r + s)) ^ 2 := by
        rw [heq_q]
      linear_combination 16 * ((r : ℚ) ^ 2 + (s : ℚ) ^ 2) ^ 2 * hsq
    have hy2 : y₀ ^ 2 = ((A : ℚ) ^ 2 * (B : ℚ) ^ 2) / (64 * (w : ℚ) ^ 6) := by
      dsimp only [y₀]
      ring
    rw [hy2, hnum]
    dsimp only [x₀]
    field_simp
    ring
  have hNonsing : (congCurve n).toAffine.Nonsingular x₀ y₀ := by
    rw [WeierstrassCurve.Affine.nonsingular_iff']
    refine ⟨hEq, Or.inr ?_⟩
    change 2 * y₀ + 0 * x₀ + 0 ≠ 0
    intro h2y
    exact hy₀_ne (by linarith)
  let P₀ : (congCurve n).toAffine.Point := .some x₀ y₀ hNonsing
  obtain ⟨j, w₀, hw₀_odd, hw_fac⟩ := int_factor_two w hw0
  have hz₀_val : Val2Eq (j + 1) (zCoord P₀) := by
    refine ⟨-(w₀ * A), B, by have := int_mul_odd hw₀_odd hA_odd; omega, hB_odd, ?_⟩
    simp only [zCoord, P₀, x₀, y₀]
    have hwf_q : (w : ℚ) = (2 : ℚ) ^ j * (w₀ : ℚ) := by exact_mod_cast hw_fac
    push_cast
    rw [hwf_q]
    have hw0q : (w₀ : ℚ) ≠ 0 := by exact_mod_cast (show w₀ ≠ 0 by omega)
    have h2j : (2 : ℚ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    field_simp
    rw [pow_succ]
    ring
  have hw₀_val : Val2Ge (3 * (j + 1)) (-1 / y₀) := by
    refine ⟨-(w₀ ^ 3), A * B, int_mul_odd hA_odd hB_odd, ?_⟩
    simp only [y₀]
    have hwf_q : (w : ℚ) = (2 : ℚ) ^ j * (w₀ : ℚ) := by exact_mod_cast hw_fac
    push_cast
    rw [hwf_q]
    field_simp
    rw [show 3 * (j + 1) = j * 3 + 3 by omega, pow_add, pow_mul]
    ring
  have hIn : InEk n (j + 1) P₀ :=
    Or.inr ⟨x₀, y₀, hNonsing, rfl, hy₀_ne, val2Eq_to_ge hz₀_val, hw₀_val⟩
  exact ⟨P₀, not_isOfFinAddOrder_of_inEk (by omega) hIn hz₀_val⟩

private lemma cast_nsmul_eq_zero {W₁ W₂ : WeierstrassCurve ℚ} (h : W₁ = W₂)
    (P : W₁.toAffine.Point) (m : ℕ) (hm : m • (h ▸ P : W₂.toAffine.Point) = 0) :
    m • P = 0 := by
  subst h
  exact hm

end OMA.ProofBSDCongruent

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R2.H2 := by
  intro n v _ htriple
  obtain ⟨r, s, w, hs, hsr, _, hodd, heq⟩ := htriple
  obtain ⟨P₀, hP₀⟩ := OMA.ProofBSDCongruent.congruent_point_infinite_order n r s w hs hsr hodd heq
  let W : WeierstrassCurve ℚ := ⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩
  let W' : WeierstrassCurve ℚ := v • W
  have hback : v⁻¹ • W' = W := inv_smul_smul v W
  let P₀' : (v⁻¹ • W').toAffine.Point := hback.symm ▸ P₀
  let φ := OMA.ProofBSDCongruent.variableChangePointHom W' v⁻¹
  refine ⟨φ P₀', ?_⟩
  intro hfin
  change IsOfFinAddOrder (φ P₀') at hfin
  rw [isOfFinAddOrder_iff_nsmul_eq_zero] at hfin
  obtain ⟨m, hm, hm0⟩ := hfin
  rw [← map_nsmul, ← map_zero φ] at hm0
  have hP0'_zero : m • P₀' = 0 := OMA.ProofBSDCongruent.variableChangePointHom_injective W' v⁻¹ hm0
  have hP0_zero : m • P₀ = 0 :=
    OMA.ProofBSDCongruent.cast_nsmul_eq_zero hback.symm P₀ m hP0'_zero
  exact hP₀ ((isOfFinAddOrder_iff_nsmul_eq_zero).mpr ⟨m, hm, hP0_zero⟩)
