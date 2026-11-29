import Mathlib

/-! Finite signed Gram sums and a Cauchy–Schwarz bound for an entire block
of absolute inner products with a single test vector. -/

open Finset
namespace ChowlaGram

theorem signed_gram {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (u : ι → κ → ℝ) (c : ι → ℝ) (hc : ∀ i ∈ S, |c i| ≤ 1)
    {R : ℝ} (row : ∀ i ∈ S, (∑ j ∈ S, |∑ z ∈ T, u i z * u j z|) ≤ R) :
    (∑ z ∈ T, (∑ i ∈ S, c i * u i z)^2) ≤ (S.card:ℝ)*R := by
  classical
  calc
    _ = ∑ z ∈ T, ∑ i ∈ S, ∑ j ∈ S, (c i*c j)*(u i z*u j z) := by
      apply sum_congr rfl
      intro z _
      rw [pow_two, sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      exact sum_congr rfl (fun j _ => by ring)
    _ = ∑ i ∈ S, ∑ j ∈ S, (c i*c j)*(∑ z ∈ T, u i z*u j z) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, |∑ z ∈ T, u i z*u j z| := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      have coeff : |c i| * |c j| ≤ 1 := by
        simpa using mul_le_mul (hc i hi) (hc j hj) (abs_nonneg _) zero_le_one
      calc
        _ ≤ |(c i*c j)*(∑ z ∈ T, u i z*u j z)| := le_abs_self _
        _ = (|c i| * |c j|)* |∑ z ∈ T, u i z*u j z| := by rw [abs_mul,abs_mul]
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right coeff (abs_nonneg (∑ z ∈ T, u i z*u j z))
    _ ≤ ∑ _i ∈ S, R := sum_le_sum row
    _ = _ := by simp

theorem abs_block_sq {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (u : ι → κ → ℝ) (v : κ → ℝ) {R V : ℝ}
    (row : ∀ i ∈ S, (∑ j ∈ S, |∑ z ∈ T, u i z * u j z|) ≤ R)
    (test : (∑ z ∈ T, v z^2) ≤ V) :
    (∑ i ∈ S, |∑ z ∈ T, u i z*v z|)^2 ≤ V*((S.card:ℝ)*R) := by
  classical
  let b := fun i => ∑ z ∈ T, u i z*v z
  let c := fun i => if 0 ≤ b i then (1 : ℝ) else -1
  let w := fun z => ∑ i ∈ S, c i*u i z
  have hc (i : ι) (_hi : i ∈ S) : |c i| ≤ 1 := by dsimp [c]; split <;> norm_num
  have ab (i : ι) : |b i| = c i*b i := by
    by_cases hi : 0 ≤ b i
    · simp [c,hi,abs_of_nonneg hi]
    · simp [c,hi,abs_of_neg (lt_of_not_ge hi)]
  have expand : (∑ i ∈ S, |b i|) = ∑ z ∈ T, v z*w z := by
    calc
      _ = ∑ i ∈ S, ∑ z ∈ T, c i*(u i z*v z) := by simp only [ab,b,mul_sum]
      _ = ∑ z ∈ T, ∑ i ∈ S, c i*(u i z*v z) := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro z _
        dsimp only [w]
        rw [mul_sum]
        exact sum_congr rfl (fun i _ => by ring)
  have energy : (∑ z ∈ T, w z^2) ≤ (S.card:ℝ)*R := signed_gram S T u c hc row
  have nonneg : 0 ≤ V := (sum_nonneg (fun z (_ : z ∈ T) => sq_nonneg (v z))).trans test
  change (∑ i ∈ S, |b i|)^2 ≤ _
  rw [expand]
  exact (sum_mul_sq_le_sq_mul_sq T v w).trans
    (mul_le_mul test energy (sum_nonneg fun z _ => sq_nonneg (w z)) nonneg)

end ChowlaGram

#print axioms ChowlaGram.signed_gram
#print axioms ChowlaGram.abs_block_sq
