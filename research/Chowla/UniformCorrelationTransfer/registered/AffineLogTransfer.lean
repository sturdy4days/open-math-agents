import FixedShift
import ExactAverage

/-! A conditional interface to the fixed-affine logarithmic-saving statement in
OpenAI/math (3344da59991ed94f9ba711217b29c1d760badfa6,
OAI.NumberTheory.TwoPoint.Statements). The bound and exponent below are inputs. -/
namespace CorrelationTransfer
open Filter Finset TruncatedTranslation
open scoped Topology

/-- The affine law specialized to one real-valued arithmetic function. -/
def AffineLogInput (f : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ a₁ a₂ b₁ b₂ : ℕ,
    0<a₁ → 0<a₂ → a₁*b₂ ≠ a₂*b₁ →
    ∃ C : ℝ, 0<C ∧ ∀ X : ℝ, 3≤X →
      ‖∑ v ∈ Icc 1 ⌊X⌋₊, (f (a₁*v+b₁) : ℂ) * (f (a₂*v+b₂) : ℂ)‖ ≤
        C * X / Real.rpow (Real.log X) c

theorem fixed_shifts_of_affine_log (f : ℕ → ℝ) (law : AffineLogInput f)
    (h : ℕ) (hh : 0<h) : Tendsto (fun n : ℕ => correlation f f n h / (n:ℝ)) atTop (𝓝 0) := by
  obtain ⟨c,hc,law⟩ := law
  obtain ⟨C,hC,bound⟩ := law 1 1 0 h (by decide) (by decide) (by simpa using hh.ne')
  have logGrow : Tendsto (fun n : ℕ => (Real.log (n:ℝ))^c) atTop atTop :=
    (tendsto_rpow_atTop hc).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_ge_atTop (3:ℕ), logGrow.eventually (eventually_gt_atTop (C/ε))] with n hn large
  have nr : 3≤(n:ℝ) := by exact_mod_cast hn
  have np : 0<(n:ℝ) := by linarith
  have rat : 0<(Real.log (n:ℝ))^c := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have num : |correlation f f n h| ≤ C*(n:ℝ)/(Real.log (n:ℝ))^c := by
    specialize bound (n:ℝ) nr
    simp only [Nat.floor_natCast,one_mul,add_zero] at bound
    rw [← Finset.Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range] at bound
    have cast_sum : ((correlation f f n h : ℝ):ℂ) =
        ∑ i ∈ range n, (f (i+1) : ℂ) * (f (i+1+h) : ℂ) := by
      simp [correlation, Nat.add_right_comm]
    simp only [Nat.add_comm 1] at bound
    have reduce : Order.succ n - 1 = n := by exact Nat.succ_sub_one n
    simp only [reduce] at bound
    rw [←cast_sum,Complex.norm_real,Real.norm_eq_abs] at bound
    exact bound
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos np,div_lt_iff₀ np]
  refine num.trans_lt ((div_lt_iff₀ rat).2 ?_)
  have small := (div_lt_iff₀ hε).1 large
  nlinarith only [mul_lt_mul_of_pos_right small np]

theorem uniform_of_affine_log (law : AffineLogInput liou) :
    type_of% @ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform := by
  intro H grows _
  have trans := cross_uniform_of_fixed_shifts liou (fun _ => liou) bounded_liou
    (fun _ => bounded_liou) (fixed_shifts_of_affine_log liou law) H grows
  simpa only [←literal, liou] using trans

/-- The public fixed-affine statement expanded at its complex-valued Liouville
function. The shifts selected in the proof are (a₁,a₂,b₁,b₂) = (1,1,0,h). -/
theorem uniform_of_complex_affine_log (law :
    ∃ c : ℝ, 0 < c ∧ ∀ a₁ a₂ b₁ b₂ : ℕ,
      0 < a₁ → 0 < a₂ → a₁ * b₂ ≠ a₂ * b₁ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 3 ≤ X →
        ‖∑ n ∈ Icc 1 ⌊X⌋₊, (ArithmeticFunction.liouville (a₁*n+b₁) : ℂ) *
          (ArithmeticFunction.liouville (a₂*n+b₂) : ℂ)‖ ≤ C * X / Real.rpow (Real.log X) c) :
    type_of% @ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform := by
  apply uniform_of_affine_log
  simpa [AffineLogInput, liou] using law

#print axioms uniform_of_complex_affine_log
#print axioms fixed_shifts_of_affine_log
#print axioms uniform_of_affine_log
end CorrelationTransfer
