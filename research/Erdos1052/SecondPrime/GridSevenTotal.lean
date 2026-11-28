import GridSevenRows
import GridFiveTail

/-! Uniform bound for all finite sets of 2,7-smooth good terminals. -/
namespace SquareCore
open Finset SevenForce

theorem wallet_coarse {q : ℕ} (hq : 5 ≤ q) (x : ℕ × ℕ) :
    primeWallet q x ≤ 1+2*(1/2:ℚ)^x.1*(1/5:ℚ)^x.2 := by
  have qp : 0 < q := by omega
  have qrat : (5:ℚ) ≤ q := by exact_mod_cast hq
  have vmax : 2*loss q x ≤ 2*(1/2:ℚ)^x.1*(1/5:ℚ)^x.2 := by
    dsimp [loss]
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    exact one_div_le_one_div_of_le (by norm_num) qrat
  refine le_trans ?_ (show 1 + 2*loss q x ≤ 1 + 2*(1/2:ℚ)^x.1*(1/5:ℚ)^x.2 by linarith)
  unfold primeWallet
  dsimp only
  split_ifs with h
  · let p := gridValue q x-1
    have big : (5:ℚ) < p := by exact_mod_cast h.1
    let t : ℚ := gridValue q x
    have gv : 0 < gridValue q x := by unfold gridValue; positivity
    have pc : (p:ℚ) = t-1 := by
      dsimp [p,t]
      rw [Nat.cast_sub (by omega : 1 ≤ gridValue q x)]
      norm_num
    rw [loss_value qp]
    change gain p * price p ≤ 1 + 2*(2/t)
    calc
      gain p * price p ≤ gain p * ((p:ℚ)/(p-1)) :=
        mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
      _ = ((p:ℚ)+1)/(p-1) := div_mul_div_cancel₀ (by linarith : (p:ℚ)≠0)
      _ ≤ _ := by
        rw [pc]
        have bt : 6 < t := by linarith
        apply (div_le_iff₀ (by linarith)).mpr
        field_simp [show t≠0 by linarith]
        nlinarith
  · exact le_add_of_nonneg_right (by unfold loss; positivity)

theorem seven_full_grid (s : Finset (ℕ × ℕ)) :
    ∏ x ∈ s, primeWallet 7 x < 119/100 := by
  have h := CoreTwoFive.quinary_grid_bound (primeWallet 7) (primeWallet_one 7)
    (wallet_coarse (by decide : 5≤7)) _ seven_box s
  exact h.trans (by norm_num)

end SquareCore
