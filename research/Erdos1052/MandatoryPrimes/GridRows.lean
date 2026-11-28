import GridBasics
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Caps

/-! Rational certificate for the finite 11 by 8 smooth-terminal box. Each composite
cell has an explicit factorization. For other cells it suffices to bound the gain
even if the candidate is prime. -/
namespace SevenForce
open Finset

def wallet (x : ℕ × ℕ) : ℚ :=
  let p := gridValue x - 1
  if 3 < p ∧ p.Prime then gain p * price p else 1

private theorem wallet_nonneg (x : ℕ × ℕ) : 0 ≤ wallet x := by
  unfold wallet
  dsimp only
  split_ifs with h
  · exact mul_nonneg (by unfold gain; positivity) (le_trans zero_le_one (price_one _ h.1))
  · norm_num

private theorem composite_bound {i j a b : ℕ} (h : a*b = gridValue (i,j)-1)
    (ha : a ≠ 1) (hb : b ≠ 1) : wallet (i,j) ≤ 1 := by
  have hc := Nat.not_prime_of_mul_eq h ha hb
  simp [wallet, hc]

private theorem cell_bound {i j p : ℕ} {c : ℚ} (h : gridValue (i,j)-1 = p)
    (hb : 1 ≤ c) (hg : gain p * price p ≤ c) : wallet (i,j) ≤ c := by
  simp only [wallet, h]
  split_ifs <;> assumption

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

private theorem cell_0_0 : wallet (0,0) ≤ 1 := by norm_num [wallet, gridValue]

private theorem cell_0_1 : wallet (0,1) ≤ (82353/62500 : ℚ) := cell_bound (p := 5) rfl (by norm_num) (by decide +kernel)

private theorem cell_0_2 : wallet (0,2) ≤ (53886971/50000000 : ℚ) := cell_bound (p := 17) rfl (by norm_num) (by decide +kernel)

private theorem cell_0_3 : wallet (0,3) ≤ (51327051/50000000 : ℚ) := cell_bound (p := 53) rfl (by norm_num) (by decide +kernel)

private theorem cell_0_4 : wallet (0,4) ≤ 1 := composite_bound (a := 7) (b := 23) rfl (by decide) (by decide)

private theorem cell_0_5 : wallet (0,5) ≤ 1 := composite_bound (a := 5) (b := 97) rfl (by decide) (by decide)

private theorem cell_0_6 : wallet (0,6) ≤ 1 := composite_bound (a := 31) (b := 47) rfl (by decide) (by decide)

private theorem cell_0_7 : wallet (0,7) ≤ (50022873/50000000 : ℚ) := by
  apply cell_bound (p := 4373) rfl (by norm_num)
  calc
    gain 4373 * price 4373 ≤ gain 4373 * ((4373:ℚ)/(4373-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem row_0 : (∏ j ∈ range 8, wallet (0,j)) ≤ (2916877/2000000 : ℚ) := by
  let cells : List ℚ := (1:ℚ) :: (82353/62500:ℚ) :: (53886971/50000000:ℚ) :: (51327051/50000000:ℚ) :: (1:ℚ) :: (1:ℚ) :: (1:ℚ) :: (50022873/50000000:ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 8, cells[j]! := by
      apply prod_le_prod (fun j _ => wallet_nonneg (0,j))
      intro j hj
      have bound := mem_range.mp hj
      interval_cases j
      · exact cell_0_0
      · exact cell_0_1
      · exact cell_0_2
      · exact cell_0_3
      · exact cell_0_4
      · exact cell_0_5
      · exact cell_0_6
      · exact cell_0_7
    _ ≤ _ := by decide +kernel

private theorem cell_1_0 : wallet (1,0) ≤ 1 := by norm_num [wallet, gridValue]

private theorem cell_1_1 : wallet (1,1) ≤ (112135091/100000000 : ℚ) := cell_bound (p := 11) rfl (by norm_num) (by decide +kernel)

private theorem cell_1_2 : wallet (1,2) ≤ 1 := composite_bound (a := 5) (b := 7) rfl (by decide) (by decide)

private theorem cell_1_3 : wallet (1,3) ≤ (50566307/50000000 : ℚ) := cell_bound (p := 107) rfl (by norm_num) (by decide +kernel)

private theorem cell_1_4 : wallet (1,4) ≤ 1 := composite_bound (a := 17) (b := 19) rfl (by decide) (by decide)

private theorem cell_1_5 : wallet (1,5) ≤ (12517891/12500000 : ℚ) := cell_bound (p := 971) rfl (by norm_num) (by decide +kernel)

private theorem cell_1_6 : wallet (1,6) ≤ 1 := composite_bound (a := 5) (b := 583) rfl (by decide) (by decide)

private theorem cell_1_7 : wallet (1,7) ≤ (25005717/25000000 : ℚ) := by
  apply cell_bound (p := 8747) rfl (by norm_num)
  calc
    gain 8747 * price 8747 ≤ gain 8747 * ((8747:ℚ)/(8747-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem row_1 : (∏ j ∈ range 8, wallet (1,j)) ≤ (709959/625000 : ℚ) := by
  let cells : List ℚ := (1:ℚ) :: (112135091/100000000:ℚ) :: (1:ℚ) :: (50566307/50000000:ℚ) :: (1:ℚ) :: (12517891/12500000:ℚ) :: (1:ℚ) :: (25005717/25000000:ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 8, cells[j]! := by
      apply prod_le_prod (fun j _ => wallet_nonneg (1,j))
      intro j hj
      have bound := mem_range.mp hj
      interval_cases j
      · exact cell_1_0
      · exact cell_1_1
      · exact cell_1_2
      · exact cell_1_3
      · exact cell_1_4
      · exact cell_1_5
      · exact cell_1_6
      · exact cell_1_7
    _ ≤ _ := by decide +kernel

private theorem cell_2_0 : wallet (2,0) ≤ (124574629/100000000 : ℚ) := cell_bound (p := 7) rfl (by norm_num) (by decide +kernel)

private theorem cell_2_1 : wallet (2,1) ≤ (52747357/50000000 : ℚ) := cell_bound (p := 23) rfl (by norm_num) (by decide +kernel)

private theorem cell_2_2 : wallet (2,2) ≤ (6367931/6250000 : ℚ) := cell_bound (p := 71) rfl (by norm_num) (by decide +kernel)

private theorem cell_2_3 : wallet (2,3) ≤ 1 := composite_bound (a := 5) (b := 43) rfl (by decide) (by decide)

private theorem cell_2_4 : wallet (2,4) ≤ (626289/625000 : ℚ) := cell_bound (p := 647) rfl (by norm_num) (by decide +kernel)

private theorem cell_2_5 : wallet (2,5) ≤ 1 := composite_bound (a := 29) (b := 67) rfl (by decide) (by decide)

private theorem cell_2_6 : wallet (2,6) ≤ 1 := composite_bound (a := 7) (b := 833) rfl (by decide) (by decide)

private theorem cell_2_7 : wallet (2,7) ≤ 1 := composite_bound (a := 5) (b := 3499) rfl (by decide) (by decide)

private theorem row_2 : (∏ j ∈ range 8, wallet (2,j)) ≤ (3354389/2500000 : ℚ) := by
  let cells : List ℚ := (124574629/100000000:ℚ) :: (52747357/50000000:ℚ) :: (6367931/6250000:ℚ) :: (1:ℚ) :: (626289/625000:ℚ) :: (1:ℚ) :: (1:ℚ) :: (1:ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 8, cells[j]! := by
      apply prod_le_prod (fun j _ => wallet_nonneg (2,j))
      intro j hj
      have bound := mem_range.mp hj
      interval_cases j
      · exact cell_2_0
      · exact cell_2_1
      · exact cell_2_2
      · exact cell_2_3
      · exact cell_2_4
      · exact cell_2_5
      · exact cell_2_6
      · exact cell_2_7
    _ ≤ _ := by decide +kernel

private theorem cell_3_0 : wallet (3,0) ≤ 1 := composite_bound (a := 3) (b := 5) rfl (by decide) (by decide)

private theorem cell_3_1 : wallet (3,1) ≤ (102673941/100000000 : ℚ) := cell_bound (p := 47) rfl (by norm_num) (by decide +kernel)

private theorem cell_3_2 : wallet (3,2) ≤ 1 := composite_bound (a := 11) (b := 13) rfl (by decide) (by decide)

private theorem cell_3_3 : wallet (3,3) ≤ (100348489/100000000 : ℚ) := cell_bound (p := 431) rfl (by norm_num) (by decide +kernel)

private theorem cell_3_4 : wallet (3,4) ≤ 1 := composite_bound (a := 5) (b := 259) rfl (by decide) (by decide)

private theorem cell_3_5 : wallet (3,5) ≤ 1 := composite_bound (a := 13) (b := 299) rfl (by decide) (by decide)

private theorem cell_3_6 : wallet (3,6) ≤ 1 := composite_bound (a := 107) (b := 109) rfl (by decide) (by decide)

private theorem cell_3_7 : wallet (3,7) ≤ 1 := composite_bound (a := 11) (b := 3181) rfl (by decide) (by decide)

private theorem row_3 : (∏ j ∈ range 8, wallet (3,j)) ≤ (412127/400000 : ℚ) := by
  let cells : List ℚ := (1:ℚ) :: (102673941/100000000:ℚ) :: (1:ℚ) :: (100348489/100000000:ℚ) :: (1:ℚ) :: (1:ℚ) :: (1:ℚ) :: (1:ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 8, cells[j]! := by
      apply prod_le_prod (fun j _ => wallet_nonneg (3,j))
      intro j hj
      have bound := mem_range.mp hj
      interval_cases j
      · exact cell_3_0
      · exact cell_3_1
      · exact cell_3_2
      · exact cell_3_3
      · exact cell_3_4
      · exact cell_3_5
      · exact cell_3_6
      · exact cell_3_7
    _ ≤ _ := by decide +kernel

private theorem cell_4_0 : wallet (4,0) ≤ (52587871/50000000 : ℚ) := cell_bound (p := 31) rfl (by norm_num) (by decide +kernel)

private theorem cell_4_1 : wallet (4,1) ≤ 1 := composite_bound (a := 5) (b := 19) rfl (by decide) (by decide)

private theorem cell_4_2 : wallet (4,2) ≤ 1 := composite_bound (a := 7) (b := 41) rfl (by decide) (by decide)

private theorem cell_4_3 : wallet (4,3) ≤ (50078011/50000000 : ℚ) := cell_bound (p := 863) rfl (by norm_num) (by decide +kernel)

private theorem cell_4_4 : wallet (4,4) ≤ (100077221/100000000 : ℚ) := by
  apply cell_bound (p := 2591) rfl (by norm_num)
  calc
    gain 2591 * price 2591 ≤ gain 2591 * ((2591:ℚ)/(2591-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_4_5 : wallet (4,5) ≤ 1 := composite_bound (a := 5) (b := 1555) rfl (by decide) (by decide)

private theorem cell_4_6 : wallet (4,6) ≤ (4000343/4000000 : ℚ) := by
  apply cell_bound (p := 23327) rfl (by norm_num)
  calc
    gain 23327 * price 23327 ≤ gain 23327 * ((23327:ℚ)/(23327-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_4_7 : wallet (4,7) ≤ 1 := composite_bound (a := 47) (b := 1489) rfl (by decide) (by decide)

private theorem row_4 : (∏ j ∈ range 8, wallet (4,j)) ≤ (10543023/10000000 : ℚ) := by
  let cells : List ℚ := (52587871/50000000:ℚ) :: (1:ℚ) :: (1:ℚ) :: (50078011/50000000:ℚ) :: (100077221/100000000:ℚ) :: (1:ℚ) :: (4000343/4000000:ℚ) :: (1:ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 8, cells[j]! := by
      apply prod_le_prod (fun j _ => wallet_nonneg (4,j))
      intro j hj
      have bound := mem_range.mp hj
      interval_cases j
      · exact cell_4_0
      · exact cell_4_1
      · exact cell_4_2
      · exact cell_4_3
      · exact cell_4_4
      · exact cell_4_5
      · exact cell_4_6
      · exact cell_4_7
    _ ≤ _ := by decide +kernel

private theorem cell_5_0 : wallet (5,0) ≤ 1 := composite_bound (a := 3) (b := 21) rfl (by decide) (by decide)

private theorem cell_5_1 : wallet (5,1) ≤ (10057151/10000000 : ℚ) := cell_bound (p := 191) rfl (by norm_num) (by decide +kernel)

private theorem cell_5_2 : wallet (5,2) ≤ 1 := composite_bound (a := 5) (b := 115) rfl (by decide) (by decide)

private theorem cell_5_3 : wallet (5,3) ≤ 1 := composite_bound (a := 11) (b := 157) rfl (by decide) (by decide)

private theorem cell_5_4 : wallet (5,4) ≤ 1 := composite_bound (a := 71) (b := 73) rfl (by decide) (by decide)

private theorem cell_5_5 : wallet (5,5) ≤ (50006431/50000000 : ℚ) := by
  apply cell_bound (p := 15551) rfl (by norm_num)
  calc
    gain 15551 * price 15551 ≤ gain 15551 * ((15551:ℚ)/(15551-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_5_6 : wallet (5,6) ≤ 1 := composite_bound (a := 5) (b := 9331) rfl (by decide) (by decide)

private theorem cell_5_7 : wallet (5,7) ≤ (100001429/100000000 : ℚ) := by
  apply cell_bound (p := 139967) rfl (by norm_num)
  calc
    gain 139967 * price 139967 ≤ gain 139967 * ((139967:ℚ)/(139967-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem row_5 : (∏ j ∈ range 8, wallet (5,j)) ≤ (10058589/10000000 : ℚ) := by
  let cells : List ℚ := (1:ℚ) :: (10057151/10000000:ℚ) :: (1:ℚ) :: (1:ℚ) :: (1:ℚ) :: (50006431/50000000:ℚ) :: (1:ℚ) :: (100001429/100000000:ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 8, cells[j]! := by
      apply prod_le_prod (fun j _ => wallet_nonneg (5,j))
      intro j hj
      have bound := mem_range.mp hj
      interval_cases j
      · exact cell_5_0
      · exact cell_5_1
      · exact cell_5_2
      · exact cell_5_3
      · exact cell_5_4
      · exact cell_5_5
      · exact cell_5_6
      · exact cell_5_7
    _ ≤ _ := by decide +kernel

private theorem cell_6_0 : wallet (6,0) ≤ (100960353/100000000 : ℚ) := cell_bound (p := 127) rfl (by norm_num) (by decide +kernel)

private theorem cell_6_1 : wallet (6,1) ≤ (100392239/100000000 : ℚ) := cell_bound (p := 383) rfl (by norm_num) (by decide +kernel)

private theorem cell_6_2 : wallet (6,2) ≤ (50086957/50000000 : ℚ) := by
  apply cell_bound (p := 1151) rfl (by norm_num)
  calc
    gain 1151 * price 1151 ≤ gain 1151 * ((1151:ℚ)/(1151-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_6_3 : wallet (6,3) ≤ 1 := composite_bound (a := 5) (b := 691) rfl (by decide) (by decide)

private theorem cell_6_4 : wallet (6,4) ≤ 1 := composite_bound (a := 7) (b := 1481) rfl (by decide) (by decide)

private theorem cell_6_5 : wallet (6,5) ≤ 1 := composite_bound (a := 19) (b := 1637) rfl (by decide) (by decide)

private theorem cell_6_6 : wallet (6,6) ≤ 1 := composite_bound (a := 23) (b := 4057) rfl (by decide) (by decide)

private theorem cell_6_7 : wallet (6,7) ≤ 1 := composite_bound (a := 5) (b := 55987) rfl (by decide) (by decide)

private theorem row_6 : (∏ j ∈ range 8, wallet (6,j)) ≤ (634579/625000 : ℚ) := by
  let cells : List ℚ := (100960353/100000000:ℚ) :: (100392239/100000000:ℚ) :: (50086957/50000000:ℚ) :: (1:ℚ) :: (1:ℚ) :: (1:ℚ) :: (1:ℚ) :: (1:ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 8, cells[j]! := by
      apply prod_le_prod (fun j _ => wallet_nonneg (6,j))
      intro j hj
      have bound := mem_range.mp hj
      interval_cases j
      · exact cell_6_0
      · exact cell_6_1
      · exact cell_6_2
      · exact cell_6_3
      · exact cell_6_4
      · exact cell_6_5
      · exact cell_6_6
      · exact cell_6_7
    _ ≤ _ := by decide +kernel

private theorem cell_7_0 : wallet (7,0) ≤ 1 := composite_bound (a := 3) (b := 85) rfl (by decide) (by decide)

private theorem cell_7_1 : wallet (7,1) ≤ 1 := composite_bound (a := 13) (b := 59) rfl (by decide) (by decide)

private theorem cell_7_2 : wallet (7,2) ≤ 1 := composite_bound (a := 7) (b := 329) rfl (by decide) (by decide)

private theorem cell_7_3 : wallet (7,3) ≤ (6251809/6250000 : ℚ) := by
  apply cell_bound (p := 6911) rfl (by norm_num)
  calc
    gain 6911 * price 6911 ≤ gain 6911 * ((6911:ℚ)/(6911-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_7_4 : wallet (7,4) ≤ 1 := composite_bound (a := 5) (b := 4147) rfl (by decide) (by decide)

private theorem cell_7_5 : wallet (7,5) ≤ (6250201/6250000 : ℚ) := by
  apply cell_bound (p := 62207) rfl (by norm_num)
  calc
    gain 62207 * price 62207 ≤ gain 62207 * ((62207:ℚ)/(62207-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_7_6 : wallet (7,6) ≤ 1 := composite_bound (a := 431) (b := 433) rfl (by decide) (by decide)

private theorem cell_7_7 : wallet (7,7) ≤ 1 := composite_bound (a := 13) (b := 43067) rfl (by decide) (by decide)

private theorem row_7 : (∏ j ∈ range 8, wallet (7,j)) ≤ (10003217/10000000 : ℚ) := by
  let cells : List ℚ := (1:ℚ) :: (1:ℚ) :: (1:ℚ) :: (6251809/6250000:ℚ) :: (1:ℚ) :: (6250201/6250000:ℚ) :: (1:ℚ) :: (1:ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 8, cells[j]! := by
      apply prod_le_prod (fun j _ => wallet_nonneg (7,j))
      intro j hj
      have bound := mem_range.mp hj
      interval_cases j
      · exact cell_7_0
      · exact cell_7_1
      · exact cell_7_2
      · exact cell_7_3
      · exact cell_7_4
      · exact cell_7_5
      · exact cell_7_6
      · exact cell_7_7
    _ ≤ _ := by decide +kernel

private theorem cell_8_0 : wallet (8,0) ≤ 1 := composite_bound (a := 7) (b := 73) rfl (by decide) (by decide)

private theorem cell_8_1 : wallet (8,1) ≤ 1 := composite_bound (a := 5) (b := 307) rfl (by decide) (by decide)

private theorem cell_8_2 : wallet (8,2) ≤ 1 := composite_bound (a := 17) (b := 271) rfl (by decide) (by decide)

private theorem cell_8_3 : wallet (8,3) ≤ 1 := composite_bound (a := 23) (b := 601) rfl (by decide) (by decide)

private theorem cell_8_4 : wallet (8,4) ≤ 1 := composite_bound (a := 113) (b := 367) rfl (by decide) (by decide)

private theorem cell_8_5 : wallet (8,5) ≤ 1 := composite_bound (a := 5) (b := 24883) rfl (by decide) (by decide)

private theorem cell_8_6 : wallet (8,6) ≤ 1 := composite_bound (a := 7) (b := 53321) rfl (by decide) (by decide)

private theorem cell_8_7 : wallet (8,7) ≤ 1 := composite_bound (a := 523) (b := 2141) rfl (by decide) (by decide)

private theorem row_8 : (∏ j ∈ range 8, wallet (8,j)) ≤ (1 : ℚ) := by
  let cells : List ℚ := (1:ℚ) :: (1:ℚ) :: (1:ℚ) :: (1:ℚ) :: (1:ℚ) :: (1:ℚ) :: (1:ℚ) :: (1:ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 8, cells[j]! := by
      apply prod_le_prod (fun j _ => wallet_nonneg (8,j))
      intro j hj
      have bound := mem_range.mp hj
      interval_cases j
      · exact cell_8_0
      · exact cell_8_1
      · exact cell_8_2
      · exact cell_8_3
      · exact cell_8_4
      · exact cell_8_5
      · exact cell_8_6
      · exact cell_8_7
    _ ≤ _ := by decide +kernel

private theorem cell_9_0 : wallet (9,0) ≤ 1 := composite_bound (a := 3) (b := 341) rfl (by decide) (by decide)

private theorem cell_9_1 : wallet (9,1) ≤ 1 := composite_bound (a := 37) (b := 83) rfl (by decide) (by decide)

private theorem cell_9_2 : wallet (9,2) ≤ 1 := composite_bound (a := 5) (b := 1843) rfl (by decide) (by decide)

private theorem cell_9_3 : wallet (9,3) ≤ (20001447/20000000 : ℚ) := by
  apply cell_bound (p := 27647) rfl (by norm_num)
  calc
    gain 27647 * price 27647 ≤ gain 27647 * ((27647:ℚ)/(27647-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_9_4 : wallet (9,4) ≤ 1 := composite_bound (a := 7) (b := 11849) rfl (by decide) (by decide)

private theorem cell_9_5 : wallet (9,5) ≤ 1 := composite_bound (a := 11) (b := 22621) rfl (by decide) (by decide)

private theorem cell_9_6 : wallet (9,6) ≤ 1 := composite_bound (a := 5) (b := 149299) rfl (by decide) (by decide)

private theorem cell_9_7 : wallet (9,7) ≤ 1 := composite_bound (a := 23) (b := 97369) rfl (by decide) (by decide)

private theorem row_9 : (∏ j ∈ range 8, wallet (9,j)) ≤ (2500181/2500000 : ℚ) := by
  let cells : List ℚ := (1:ℚ) :: (1:ℚ) :: (1:ℚ) :: (20001447/20000000:ℚ) :: (1:ℚ) :: (1:ℚ) :: (1:ℚ) :: (1:ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 8, cells[j]! := by
      apply prod_le_prod (fun j _ => wallet_nonneg (9,j))
      intro j hj
      have bound := mem_range.mp hj
      interval_cases j
      · exact cell_9_0
      · exact cell_9_1
      · exact cell_9_2
      · exact cell_9_3
      · exact cell_9_4
      · exact cell_9_5
      · exact cell_9_6
      · exact cell_9_7
    _ ≤ _ := by decide +kernel

private theorem cell_10_0 : wallet (10,0) ≤ 1 := composite_bound (a := 23) (b := 89) rfl (by decide) (by decide)

private theorem cell_10_1 : wallet (10,1) ≤ (100032563/100000000 : ℚ) := by
  apply cell_bound (p := 6143) rfl (by norm_num)
  calc
    gain 6143 * price 6143 ≤ gain 6143 * ((6143:ℚ)/(6143-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_10_2 : wallet (10,2) ≤ 1 := composite_bound (a := 7) (b := 2633) rfl (by decide) (by decide)

private theorem cell_10_3 : wallet (10,3) ≤ 1 := composite_bound (a := 5) (b := 11059) rfl (by decide) (by decide)

private theorem cell_10_4 : wallet (10,4) ≤ (50000603/50000000 : ℚ) := by
  apply cell_bound (p := 165887) rfl (by norm_num)
  calc
    gain 165887 * price 165887 ≤ gain 165887 * ((165887:ℚ)/(165887-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_10_5 : wallet (10,5) ≤ (50000201/50000000 : ℚ) := by
  apply cell_bound (p := 497663) rfl (by norm_num)
  calc
    gain 497663 * price 497663 ≤ gain 497663 * ((497663:ℚ)/(497663-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_10_6 : wallet (10,6) ≤ 1 := composite_bound (a := 17) (b := 87823) rfl (by decide) (by decide)

private theorem cell_10_7 : wallet (10,7) ≤ 1 := composite_bound (a := 5) (b := 895795) rfl (by decide) (by decide)

private theorem row_10 : (∏ j ∈ range 8, wallet (10,j)) ≤ (5001709/5000000 : ℚ) := by
  let cells : List ℚ := (1:ℚ) :: (100032563/100000000:ℚ) :: (1:ℚ) :: (1:ℚ) :: (50000603/50000000:ℚ) :: (50000201/50000000:ℚ) :: (1:ℚ) :: (1:ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 8, cells[j]! := by
      apply prod_le_prod (fun j _ => wallet_nonneg (10,j))
      intro j hj
      have bound := mem_range.mp hj
      interval_cases j
      · exact cell_10_0
      · exact cell_10_1
      · exact cell_10_2
      · exact cell_10_3
      · exact cell_10_4
      · exact cell_10_5
      · exact cell_10_6
      · exact cell_10_7
    _ ≤ _ := by decide +kernel

theorem full_box : (∏ x ∈ (range 11 ×ˢ range 8), wallet x) < (2468/1000 : ℚ) := by
  rw [prod_product]
  let bounds : List ℚ := (2916877/2000000:ℚ) :: (709959/625000:ℚ) :: (3354389/2500000:ℚ) :: (412127/400000:ℚ) :: (10543023/10000000:ℚ) :: (10058589/10000000:ℚ) :: (634579/625000:ℚ) :: (10003217/10000000:ℚ) :: (1:ℚ) :: (2500181/2500000:ℚ) :: (5001709/5000000:ℚ) :: []
  calc
    _ ≤ ∏ i ∈ range 11, bounds[i]! := by
      apply prod_le_prod (fun i _ => prod_nonneg (fun j _ => wallet_nonneg (i,j)))
      intro i hi
      have small := mem_range.mp hi
      interval_cases i
      · exact row_0
      · exact row_1
      · exact row_2
      · exact row_3
      · exact row_4
      · exact row_5
      · exact row_6
      · exact row_7
      · exact row_8
      · exact row_9
      · exact row_10
    _ < _ := by decide +kernel

end SevenForce
