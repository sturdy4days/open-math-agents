import Mathlib

/-! Cover the last incomplete block by the final complete block ending at H.
This keeps every index within the range of the available Gram estimates. -/

open Finset
namespace ChowlaGram

theorem cover_full_blocks (f : ℕ → ℝ) {H K : ℕ} (hK : 0<K) (hKH : K≤H)
    (pos : ∀ i < H, 0 ≤ f i) {x : ℝ}
    (block : ∀ b, b+K≤H → (∑ i ∈ range K, f (b+i)) ≤ x) :
    (∑ i ∈ range H, f i) ≤ ((H/K:ℕ)+1:ℝ)*x := by
  have full (q : ℕ) : q*K≤H → (∑ i ∈ range (q*K), f i) ≤ (q:ℝ)*x := by
    induction q with
    | zero => simp
    | succ q ih =>
      intro hs
      rw [Nat.succ_mul] at hs ⊢
      rw [sum_range_add]
      have a := ih (show q*K≤H by omega)
      have b := block (q*K) hs
      push_cast
      linarith
  let q := H/K
  have qK : q*K≤H := Nat.div_mul_le_self _ _
  have split : q*K + H%K = H := by dsimp [q]; simpa only [Nat.mul_comm] using Nat.div_add_mod H K
  have rem := Nat.mod_lt H hK
  have tail : (∑ i ∈ Ico (q*K) H, f i) ≤ x := by
    calc
      _ ≤ ∑ i ∈ Ico (H-K) H, f i := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact Ico_subset_Ico_left (by omega)
        · intro i hi _
          exact pos i (mem_Ico.mp hi).2
      _ = ∑ i ∈ range K, f (H-K+i) := by
        rw [sum_Ico_eq_sum_range,show H-(H-K)=K by omega]
      _ ≤ x := block (H-K) (by omega)
  have front := full q qK
  have cover := sum_range_add_sum_Ico f qK
  change _ ≤ ((q:ℝ)+1)*x
  linarith

theorem normalized_blocks_sq (f : ℕ → ℝ) {N H K : ℕ} {A : ℝ}
    (hK : 0<K) (hKH : K≤H) (hN : 0<N) (hf : ∀ i<H, 0≤f i)
    (blocks : ∀ b, b+K≤H → (∑ i ∈ range K, f (b+i))^2 ≤
      2*(N:ℝ)*K*(N + 2*(K:ℝ)*N*A + 2*(K:ℝ)^2)) :
    ((∑ i ∈ range H, f i)/((N:ℝ)*H))^2 ≤ 8*(1/(K:ℝ)+2*A+2*(K:ℝ)/N) := by
  let X := 2*(N:ℝ)*K*(N + 2*(K:ℝ)*N*A + 2*(K:ℝ)^2)
  have Xpos : 0 ≤ X := (sq_nonneg _).trans (blocks 0 (by simpa using hKH))
  have root : (Real.sqrt X)^2=X := Real.sq_sqrt Xpos
  have cover := cover_full_blocks f hK hKH hf
    (x:=Real.sqrt X) (fun b hb => Real.le_sqrt_of_sq_le (blocks b hb))
  have kR : 0<(K:ℝ) := by exact_mod_cast hK
  have hR : 0<(H:ℝ) := by exact_mod_cast (hK.trans_le hKH)
  have nR : 0<(N:ℝ) := by exact_mod_cast hN
  have qk : (H/K+1)*K ≤ 2*H := by
    rw [Nat.add_mul]
    have := Nat.div_mul_le_self H K
    omega
  have qR : ((H/K:ℕ):ℝ)+1 ≤ 2*(H:ℝ)/K := by
    apply (le_div_iff₀ kR).mpr
    exact_mod_cast qk
  have numer : (∑ i ∈ range H, f i) ≤ (2*(H:ℝ)/K)*Real.sqrt X :=
    cover.trans (mul_le_mul_of_nonneg_right qR (Real.sqrt_nonneg _))
  have avg : (∑ i ∈ range H, f i)/((N:ℝ)*H) ≤ (2/((N:ℝ)*K))*Real.sqrt X := by
    apply (div_le_iff₀ (mul_pos nR hR)).mpr
    calc
      _ ≤ (2*(H:ℝ)/K)*Real.sqrt X := numer
      _ = _ := by field_simp
  have ps : 0 ≤ (∑ i ∈ range H, f i)/((N:ℝ)*H) :=
    div_nonneg (sum_nonneg fun i hi => hf i (mem_range.mp hi)) (mul_pos nR hR).le
  calc
    _ ≤ ((2/((N:ℝ)*K))*Real.sqrt X)^2 := pow_le_pow_left₀ ps avg 2
    _ = _ := by
      rw [mul_pow,root]
      dsimp [X]
      field_simp
      ring

end ChowlaGram

#print axioms ChowlaGram.cover_full_blocks
#print axioms ChowlaGram.normalized_blocks_sq
