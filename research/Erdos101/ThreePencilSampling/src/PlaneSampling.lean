import Mathlib

/-! Bivariate Veronese evaluations as linear forms on bounded-degree real polynomials. -/
namespace PlaneSampling

open Finset MvPolynomial
open scoped Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)
noncomputable abbrev Space (d : ℕ) := restrictTotalDegree (Fin 2) ℝ d

private theorem total_exponent (s : Fin 2 →₀ ℕ) :
    (s.sum fun _ e => e) = s 0 + s 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two]

private theorem monomial_count (d : ℕ) :
    (∑ k ∈ range (d+1), (k+1)) = (d+2).choose 2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ (d+2) 1, Nat.choose_one_right]
    change (d+2).choose 2 + (d+1+1) = d+2 + (d+2).choose 2
    omega

/-- The dimension equals the number of monomials x^i y^j with i+j ≤ d. -/
theorem finrank (d : ℕ) : Module.finrank ℝ (Space d) = (d+2).choose 2 := by
  let M := {s : Fin 2 →₀ ℕ | (s.sum fun _ e => e) ≤ d}
  let exps (x y : ℕ) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![x,y]
  have zero_at (x y : ℕ) : exps x y 0 = x := by simp [exps]
  have one_at (x y : ℕ) : exps x y 1 = y := by simp [exps]
  let pick (s : M) : (k : Fin (d+1)) × Fin (k.val+1) :=
    ⟨⟨s.val 0+s.val 1, by have h := s.property; change (s.val.sum fun _ e => e) ≤ d at h;
                          rw [total_exponent] at h; omega⟩,
     ⟨s.val 0, by dsimp; omega⟩⟩
  let unpack (t : (k : Fin (d+1)) × Fin (k.val+1)) : M :=
    ⟨exps t.2.val (t.1.val-t.2.val), by
      change ((exps _ _).sum fun _ e => e) ≤ d
      rw [total_exponent,zero_at,one_at]
      have h₁ := t.1.isLt
      have h₂ := t.2.isLt
      omega⟩
  let e : M ≃ ((k : Fin (d+1)) × Fin (k.val+1)) :=
    { toFun := pick, invFun := unpack
      left_inv := by
        intro s
        apply Subtype.ext
        ext i
        fin_cases i
        · exact zero_at _ _
        · change exps _ _ 1 = s.val 1
          rw [one_at]
          dsimp [pick]
          omega
      right_inv := by
        rintro ⟨k,j⟩
        have first : (pick (unpack ⟨k,j⟩)).1.val = k.val := by
          change exps j.val (k.val-j.val) 0 + exps j.val (k.val-j.val) 1 = k.val
          rw [zero_at,one_at]
          have h := j.isLt
          omega
        apply Sigma.ext (Fin.ext first)
        exact (Fin.heq_ext_iff (congrArg (·+1) first)).mpr (zero_at _ _) }
  let b := (basisRestrictSupport ℝ M).reindex e
  change Module.finrank ℝ (restrictSupport ℝ M) = _
  rw [Module.finrank_eq_card_basis b, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k => k+1)]
  exact monomial_count d

/-- Point evaluation restricted to polynomials of total degree at most d. -/
noncomputable def row (d : ℕ) (p : Plane) : Space d →ₗ[ℝ] ℝ :=
  ((aeval (R := ℝ) (fun i => p i)).toLinearMap).comp (restrictTotalDegree (Fin 2) ℝ d).subtype

theorem row_apply (d : ℕ) (p : Plane) (v : Space d) :
    row d p v = eval (fun i => p i) v.val := rfl

/-- A nonzero kernel witness gives the same zero set in W as its polynomial. -/
theorem polynomial_of_row {d : ℕ} (W : Finset Plane) (v : Space d) (ne : v ≠ 0) :
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      W.filter (fun p => eval (fun i => p i) F = 0) = W.filter (fun p => row d p v = 0) := by
  exact ⟨v.val, fun h => ne (Subtype.ext h), (mem_restrictTotalDegree _ _ _).mp v.property, rfl⟩

/-- Conversely every polynomial in the degree range supplies such a vector. -/
theorem row_of_polynomial {d : ℕ} (W : Finset Plane) (F : MvPolynomial (Fin 2) ℝ)
    (ne : F ≠ 0) (deg : F.totalDegree ≤ d) :
    ∃ v : Space d, v ≠ 0 ∧
      W.filter (fun p => row d p v = 0) = W.filter (fun p => eval (fun i => p i) F = 0) := by
  refine ⟨⟨F, (mem_restrictTotalDegree _ _ _).mpr deg⟩,?_,rfl⟩
  exact fun h => ne (congrArg Subtype.val h)

end PlaneSampling
