import CrossAverage
import CrossWindows
import FourierBlock
import BlockCover

/-! A fixed autocorrelation window bounds every growing mean of cross-correlations,
even when the bounded partner and the initial shift change with the averaging length. -/
namespace CorrelationTransfer
open Finset TruncatedTranslation Filter
open scoped Topology

theorem finite_cross (f g : ℕ → ℝ) (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1)
    (n h k : ℕ) (kp : 0 < k) (kh : k ≤ h) (kn : k ≤ n) :
    average f g n h ^ 2 ≤ 8*(1/(k:ℝ)+2*average f f n k+2*(k:ℝ)/n) := by
  let a (i : ℕ) := |correlation f g n (i+1)|
  have np : 0 < n := kp.trans_le kn
  have nr : (n:ℝ) ≠ 0 := by exact_mod_cast np.ne'
  have kr : (k:ℝ) ≠ 0 := by exact_mod_cast kp.ne'
  have scale : (k:ℝ)*n*average f f n k = ∑ i∈range k, |correlation f f n (i+1)| := by
    unfold average
    field_simp
  apply ChowlaGram.normalized_blocks_sq a kp kh np (fun i _ => abs_nonneg _)
  intro b _
  have localBound := local_block_sq f g hf hg n k (b+1) kn
  have summands : (∑ i ∈ range k, a (b+i)) = ∑ i ∈ range k, |correlation f g n (b+1+i)| := by
    apply sum_congr rfl
    intro i _
    simp [a, Nat.add_right_comm]
  rw [summands]
  calc
    _ ≤ _ := localBound
    _ = _ := by rw [←scale]; ring

theorem cross_uniform (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (hg : ∀ n x, |g n x| ≤ 1)
    (good : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧ 1/(k:ℝ) < ε ∧
      ∀ᶠ n in atTop, average f f n k < ε)
    (H : ℕ → ℕ) (grows : Tendsto H atTop atTop) :
    Tendsto (fun n => average f (g n) n (H n)) atTop (𝓝 0) :=
  GrowingWindows.tendsto_cross_uniform (fun n h => average f (g n) n h) (average f f)
    (fun n h => average_nonneg f (g n) n h) good
    (fun n h k kp kh kn => finite_cross f (g n) hf (hg n) n h k kp kh kn) H grows

#print axioms finite_cross
#print axioms cross_uniform
end CorrelationTransfer
