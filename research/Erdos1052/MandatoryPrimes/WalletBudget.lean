import GridRows
import SmoothGrid
import TerminalProduct

/-! # The price of absent smooth terminal primes. -/

namespace SevenForce
open Finset

theorem wallet_one (x : ℕ×ℕ) : 1 ≤ wallet x := by
  unfold wallet
  dsimp only
  split_ifs with ok
  · let p := gridValue x-1
    have hp : (0:ℚ)<p := by exact_mod_cast (show 0<p by dsimp [p]; omega)
    have hg : 1≤gain p := (le_div_iff₀ hp).mpr (by linarith)
    exact one_le_mul_of_one_le_of_one_le hg (price_one p ok.1)
  · rfl

private theorem wallet_upper (x : ℕ×ℕ) : wallet x ≤ 1+2*(1/2:ℚ)^x.1*(1/3:ℚ)^x.2 := by
  have gx : 0<gridValue x := by dsimp [gridValue]; positivity
  have hrec : 2*(1/2:ℚ)^x.1*(1/3:ℚ)^x.2=4/(gridValue x:ℚ) := by
    simp [gridValue,pow_succ]; field_simp; ring
  rw [hrec]
  unfold wallet
  dsimp only
  split_ifs with h
  · let p := gridValue x-1
    have big : 3<p := h.1
    have hp : (3:ℚ)<p := by exact_mod_cast big
    have hgp : (0:ℚ) < gridValue x := by exact_mod_cast gx
    have bound : gain p * price p ≤ (p+1:ℚ)/(p-1) := by
      calc _ ≤ ((p+1:ℚ)/p)*((p:ℚ)/(p-1)) := mul_le_mul_of_nonneg_left (price_le p) (by positivity)
           _ = _ := div_mul_div_cancel₀ (by linarith : (p:ℚ)≠0)
    apply bound.trans
    have pp : (p:ℚ)=gridValue x-1 := by dsimp [p]; rw [Nat.cast_sub (by omega : 1≤gridValue x)]; norm_num
    have den : 0<(p:ℚ)-1 := by linarith
    field_simp
    nlinarith
  · exact le_add_of_nonneg_right (by positivity)

theorem full_grid (s : Finset (ℕ×ℕ)) : ∏ x∈s,wallet x < 2478/1000 :=
  smooth_grid_bound wallet wallet_one wallet_upper full_box s

/-- The product of prices of any absent smooth terminals is an explicit loss
from the total ordinary-prime budget. -/
theorem omitted_budget_of_edges {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (edges : ∀ p ∈ nonterminal n, gain p*price p ≤ price (child p))
    (F : Finset (ℕ×ℕ)) (out : ∀ x∈F, ¬(gridValue x-1)∣n) :
    (∏ x∈F,wallet x) * (∏ p∈ordinary n,gain p) < 2478/1000 := by
  let T := ordinary n \ nonterminal n
  have terminal {p : ℕ} (hp : p∈T) : wallet (encode p) = gain p*price p := by
    obtain ⟨h,_⟩ := mem_sdiff.mp hp
    obtain ⟨mem,big⟩ := mem_filter.mp h
    have hpr := Nat.prime_of_mem_primeFactors mem
    simp [wallet,terminal_decode hp, hpr,big]
  have eq : (∏ p∈T,gain p*price p)=∏ x∈T.image encode,wallet x := by
    rw [prod_image (terminal_inj n)]
    exact prod_congr rfl fun p hp => (terminal hp).symm
  have disj : Disjoint F (T.image encode) := by
    refine Finset.disjoint_left.mpr fun x hx him => ?_
    obtain ⟨p,hp,rfl⟩ := mem_image.mp him
    have hv := out (encode p) hx
    rw [terminal_decode hp,Nat.add_sub_cancel] at hv
    exact hv (Nat.dvd_of_mem_primeFactors (mem_filter.mp (mem_sdiff.mp hp).1).1)
  have hlim := full_grid (F ∪ T.image encode)
  rw [prod_union disj,←eq] at hlim
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (terminalProduct_bound unit rep price price_one edges)
    (prod_nonneg fun x _ => zero_le_one.trans (wallet_one x))) hlim

end SevenForce
