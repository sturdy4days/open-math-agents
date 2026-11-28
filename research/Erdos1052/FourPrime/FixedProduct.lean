import Mathlib

/-! Rational upper bounds for a product using natural-number division rounded upwards. -/

namespace UnitaryCost.FixedProduct

abbrev Fraction := ℕ × ℕ

def value (u : Fraction) : ℚ := (u.1 : ℚ) / u.2

def rounded (acc : ℕ) (u : Fraction) : ℕ :=
  (acc * u.1 + u.2 - 1) / u.2

theorem le_rounded (acc : ℕ) {u : Fraction} (hu : 0 < u.2) :
    (acc : ℚ) * value u ≤ rounded acc u := by
  have hm := Nat.mod_lt (acc * u.1 + u.2 - 1) hu
  have hd := Nat.mod_add_div (acc * u.1 + u.2 - 1) u.2
  have hl : acc * u.1 ≤ u.2 * rounded acc u := by
    unfold rounded
    omega
  rw [Nat.mul_comm u.2 (rounded acc u)] at hl
  unfold value
  rw [← mul_div_assoc, div_le_iff₀ (by exact_mod_cast hu)]
  exact_mod_cast hl

def factor (use : Bool) (u v : Fraction) : ℚ :=
  if use then max 1 (max (value u) (value v)) else 1

def step (use : Bool) (acc : ℕ) (u v : Fraction) : ℕ :=
  if use then max acc (max (rounded acc u) (rounded acc v)) else acc

theorem le_step (use : Bool) (acc : ℕ) {u v : Fraction}
    (hu : 0 < u.2) (hv : 0 < v.2) :
    (acc : ℚ) * factor use u v ≤ step use acc u v := by
  cases use
  · simp [step, factor]
  · simp only [step, factor, if_true, Nat.cast_max]
    rw [mul_max_of_nonneg _ _ (by positivity : (0:ℚ) ≤ acc),
      mul_max_of_nonneg _ _ (by positivity : (0:ℚ) ≤ acc), mul_one]
    exact max_le_max (le_refl _) (max_le_max (le_rounded acc hu) (le_rounded acc hv))

def run (use : ℕ → Bool) (left right : ℕ → Fraction) (start acc : ℕ) : ℕ → ℕ
  | 0 => acc
  | m + 1 => step (use (start + m)) (run use left right start acc m)
      (left (start + m)) (right (start + m))

/-- A block can start with any certified incoming integer, including the preceding block's output. -/
theorem le_run (use : ℕ → Bool) (left right : ℕ → Fraction) (start acc m : ℕ)
    (hl : ∀ p, 0 < (left p).2) (hr : ∀ p, 0 < (right p).2) :
    (acc : ℚ) * ∏ i ∈ Finset.range m,
        factor (use (start + i)) (left (start + i)) (right (start + i)) ≤
      run use left right start acc m := by
  induction m with
  | zero => simp [run]
  | succ m ih =>
    simp only [Finset.prod_range_succ, ← mul_assoc, run]
    refine (mul_le_mul_of_nonneg_right ih ?_).trans (le_step _ _ (hl _) (hr _))
    cases use (start + m) <;> simp [factor]

/-- Chain verified blocks. The boundary array may round up further at each block end. -/
theorem le_blocks (use : ℕ → Bool) (left right : ℕ → Fraction) (bound : ℕ → ℕ)
    (width count : ℕ) (hl : ∀ p, 0 < (left p).2) (hr : ∀ p, 0 < (right p).2)
    (hb : ∀ i < count, run use left right (i * width) (bound i) width ≤ bound (i+1)) :
    (bound 0 : ℚ) * ∏ p ∈ Finset.range (count * width),
        factor (use p) (left p) (right p) ≤ bound count := by
  induction count with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.prod_range_add, ← mul_assoc]
    have ih' := ih (fun i hi => hb i (by omega))
    have hn : 0 ≤ ∏ i ∈ Finset.range width,
        factor (use (k*width+i)) (left (k*width+i)) (right (k*width+i)) := by
      apply Finset.prod_nonneg
      intro i _
      cases use (k*width+i) <;> simp [factor]
    exact (mul_le_mul_of_nonneg_right ih' hn).trans <|
      (le_run use left right (k*width) (bound k) width hl hr).trans
        (by exact_mod_cast hb k (Nat.lt_succ_self k))

end UnitaryCost.FixedProduct
