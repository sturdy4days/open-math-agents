import Mathlib

/-! A degree-limited polynomial cannot vanish on many points of the
power curve used in the sparse three-pencil example. -/
namespace SparsePowerCurve

open Finset
open scoped BigOperators Classical

abbrev Exponent := Fin 2 →₀ ℕ

def code (d : ℕ) (m : Exponent) : ℕ := m 0 + (d + 1) * m 1

def point (d : ℕ) (t : ℝ) : Fin 2 → ℝ := ![t, t ^ (d + 1)]

noncomputable def pull (d : ℕ) (F : MvPolynomial (Fin 2) ℝ) : Polynomial ℝ :=
  ∑ m ∈ F.support, Polynomial.monomial (code d m) (F.coeff m)

private theorem mass_le {F : MvPolynomial (Fin 2) ℝ} {m : Exponent}
    (hm : m ∈ F.support) : m 0 + m 1 ≤ F.totalDegree := by
  have h := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
  exact h

private theorem code_inj {d : ℕ} {s t : Exponent}
    (hs : s 0 ≤ d) (ht : t 0 ≤ d) (h : code d s = code d t) : s = t := by
  have h0 := congrArg (fun n => n % (d + 1)) h
  simp [code, Nat.add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hs),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le ht)] at h0
  have h1 := congrArg (fun n => n / (d + 1)) h
  simp [code, Nat.add_mul_div_left, Nat.div_eq_of_lt (Nat.lt_succ_of_le hs),
    Nat.div_eq_of_lt (Nat.lt_succ_of_le ht)] at h1
  ext i
  fin_cases i <;> assumption

theorem pull_ne_zero {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F ≠ 0) (hd : F.totalDegree ≤ d) : pull d F ≠ 0 := by
  classical
  obtain ⟨m,hm⟩ := MvPolynomial.support_nonempty.mpr hF
  have coeff : (pull d F).coeff (code d m) = F.coeff m := by
    rw [pull, Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem m hm]
    · simp
    · intro s hs hsm
      have hij : code d s ≠ code d m := by
        intro hh
        apply hsm
        exact code_inj (by have := (mass_le hs).trans hd; omega)
          (by have := (mass_le hm).trans hd; omega) hh
      simp [Polynomial.coeff_monomial, hij]
  intro h
  exact (MvPolynomial.mem_support_iff.mp hm) (by simpa [h] using coeff.symm)

theorem pull_degree {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hd : F.totalDegree ≤ d) : (pull d F).natDegree ≤ d * (d + 1) := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  refine (Polynomial.natDegree_monomial_le _).trans ?_
  have h := (mass_le hm).trans hd
  unfold code
  nlinarith [Nat.mul_le_mul_right (d+1) h, Nat.zero_le (d * m 0)]

theorem eval_pull (d : ℕ) (F : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    (pull d F).eval t = MvPolynomial.eval (point d t) F := by
  classical
  conv_rhs => rw [MvPolynomial.as_sum F]
  simp only [pull, Polynomial.eval_finsetSum, MvPolynomial.eval_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [Polynomial.eval_monomial, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp [code, point, pow_add, pow_mul]

theorem parameter_zeros {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F ≠ 0) (hd : F.totalDegree ≤ d) (T : Finset ℝ) :
    (T.filter (fun t => MvPolynomial.eval (point d t) F = 0)).card ≤ d * (d+1) := by
  refine (Polynomial.card_le_degree_of_subset_roots (p := pull d F) ?_).trans (pull_degree hd)
  intro t ht
  apply (Polynomial.mem_roots (pull_ne_zero hF hd)).mpr
  rw [Polynomial.IsRoot, eval_pull]
  exact (Finset.mem_filter.mp (Finset.mem_val.mp ht)).2

def graphPoint (d : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (point d t)

theorem graphPoint_injective (d : ℕ) : Function.Injective (graphPoint d) := by
  intro s t h
  exact congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h

theorem graph_zeros {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F ≠ 0) (hd : F.totalDegree ≤ d) (T : Finset ℝ) :
    ((T.image (graphPoint d)).filter
      (fun p => MvPolynomial.eval (fun i => p i) F = 0)).card ≤ d * (d+1) := by
  classical
  rw [Finset.filter_image]
  exact (Finset.card_image_le).trans (parameter_zeros hF hd T)

#print axioms graph_zeros
end SparsePowerCurve
