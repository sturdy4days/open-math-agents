import TruncatedTranslation

/-! A row-sum bound independent of a correlation block's starting shift. -/

namespace TruncatedTranslation
open Finset

private theorem diagonal_bound (f : ℕ → ℝ) (bounded : ∀x, |f x|≤1) (N i : ℕ) (hi : i≤N) :
    |∑ z, vec f N i z * vec f N i z| ≤ N := by
  rw [gram_eq f N i i le_rfl hi]
  simp only [Nat.sub_self, Nat.sub_zero]
  calc
    |correlation f f N 0| ≤ ∑ n∈range N, |f (n+1)*f (n+0+1)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _n∈range N, (1:ℝ) := sum_le_sum (fun x _ => by
      rw [abs_mul]
      exact (mul_le_mul (bounded _) (bounded _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
    _ = _ := by simp

/-- The diagonal costs N; each short lag occurs at most twice, and truncating
intervals loses at most K summands in each of the K entries. -/
theorem row_bound (f : ℕ → ℝ) (bounded : ∀x, |f x|≤1)
    (N K i : ℕ) (hi : i<K) (hK : K≤N) :
    (∑ j∈range K, |∑ z, vec f N i z * vec f N j z|) ≤
      (N:ℝ) + 2*((∑ h∈range K, |correlation f f N (h+1)|) + (K:ℝ)^2) := by
  let entry (j : ℕ) := |∑ z, vec f N i z * vec f N j z|
  let B (j : ℕ) := |correlation f f N (j+1)| + ((j+1:ℕ):ℝ)
  have positive (j : ℕ) : 0≤B j := by dsimp [B]; positivity
  have rowLeft : (∑ j∈range i, entry j) ≤ ∑ j∈range K, B j := calc
    _ ≤ ∑ j∈range i, B (i-1-j) := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      have eqn : i - 1 - j + 1 = i - j := by omega
      have h := gram_le f bounded N j i (by omega) (by omega)
      simpa only [entry,B,eqn,mul_comm] using h
    _ = ∑ j∈range i, B j := sum_range_reflect B i
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun j _ _ => positive j)
  have rowRight : (∑ j∈range (K-(i+1)), entry (i+1+j)) ≤ ∑ j∈range K, B j := calc
    _ ≤ ∑ j∈range (K-(i+1)), B j := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      have eqn : i+1+j-i = j+1 := by omega
      have h := gram_le f bounded N i (i+1+j) (by omega) (by omega)
      simpa only [entry,B,eqn] using h
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun j _ _ => positive j)
  have diag : entry i ≤ (N:ℝ) := diagonal_bound f bounded N i (by omega)
  have split : (∑ j∈range K, entry j) =
      (∑ j∈range i, entry j) + entry i + ∑ j∈range (K-(i+1)), entry (i+1+j) := by
    conv_lhs => rw [show K=(i+1)+(K-(i+1)) by omega,sum_range_add,sum_range_succ]
  have budget : (∑ j∈range K, B j) ≤
      (∑ j∈range K, |correlation f f N (j+1)|) + (K:ℝ)^2 := by
    change (∑ j∈range K, (|correlation f f N (j+1)| + ((j+1:ℕ):ℝ))) ≤ _
    rw [sum_add_distrib]
    apply add_le_add le_rfl
    calc ∑ j∈range K, ((j+1:ℕ):ℝ)
        ≤ ∑ _j∈range K, (K:ℝ) := sum_le_sum (fun j hj => by exact_mod_cast (mem_range.mp hj))
      _ = _ := by simp [pow_two]
  change (∑ j∈range K, entry j) ≤ _
  linarith only [split,rowLeft,rowRight,budget,diag]

/-- Move an arbitrary starting shift onto the bounded partner; no bound on b
is used. -/
theorem mixed_block (f g : ℕ → ℝ) (N b i : ℕ) (hi : i≤N) :
    (∑ z, vec f N i z * test (fun x => g (b+x)) N z) = correlation f g N (b+i) := by
  rw [mixed _ _ _ _ hi]
  unfold correlation
  apply sum_congr rfl
  intro n _
  dsimp only
  rw [show b+(n+i+1)=n+(b+i)+1 by omega]

#print axioms row_bound
#print axioms mixed_block
end TruncatedTranslation
