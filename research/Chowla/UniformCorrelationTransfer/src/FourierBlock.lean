import GramRows
import SignedGram

/-! A signed-Gram estimate for translated blocks of an arbitrary bounded
partner. Only short autocorrelations of the first sequence enter the bound. -/

namespace TruncatedTranslation
open Finset

theorem local_block_sq (f g : ℕ → ℝ) (hf : ∀x, |f x|≤1) (hg : ∀x, |g x|≤1)
    (N K b : ℕ) (hK : K≤N) :
    (∑ i∈range K, |correlation f g N (b+i)|)^2 ≤
      2*(N:ℝ)*((K:ℝ)*((N:ℝ)+2*((∑ h∈range K, |correlation f f N (h+1)|)+(K:ℝ)^2))) := by
  let u := vec f N
  let v := test (fun x => g (b+x)) N
  have gnorm := test_norm (fun x => g (b+x)) N (fun x => hg (b+x))
  have bound := ChowlaGram.abs_block_sq (range K) univ u v
    (fun i hi => row_bound f hf N K i (mem_range.mp hi) hK) gnorm
  have eq : (∑ i∈range K, |∑ z, u i z * v z|) = ∑ i∈range K, |correlation f g N (b+i)| := by
    apply sum_congr rfl
    intro i hi
    exact congrArg abs (mixed_block f g N b i ((mem_range.mp hi).le.trans hK))
  simpa only [eq,card_range] using bound

#print axioms local_block_sq
end TruncatedTranslation
