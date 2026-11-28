import GridPrimeTail
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.IntervalCases

/-! A finite certificate for the 2,7-smooth grid, omitting the repeated prime seven. -/
namespace SquareCore
open Finset SevenForce

private theorem composite_bound {i j a b : ℕ} (h : a*b = gridValue 7 (i,j)-1)
    (ha : a ≠ 1) (hb : b ≠ 1) : primeWallet 7 (i,j) ≤ 1 := by
  have hc := Nat.not_prime_of_mul_eq h ha hb
  simp [primeWallet, hc]

private theorem ineligible {i j p : ℕ} (h : gridValue 7 (i,j)-1 = p)
    (bad : ¬(5 < p ∧ p ≠ 7 ∧ p % 3 = 1)) : primeWallet 7 (i,j) ≤ 1 := by
  have b : ¬(5 < p ∧ p ≠ 7 ∧ p % 3 = 1 ∧ p.Prime) := fun hh => bad ⟨hh.1,hh.2.1,hh.2.2.1⟩
  simp [primeWallet,h,b]

private theorem cell_bound {i j p : ℕ} {c : ℚ} (h : gridValue 7 (i,j)-1 = p)
    (hb : 1 ≤ c) (hg : gain p * price p ≤ c) : primeWallet 7 (i,j) ≤ c := by
  simp only [primeWallet, h]
  split_ifs <;> assumption

private theorem nonneg (i j : ℕ) : 0 ≤ primeWallet 7 (i,j) := zero_le_one.trans (primeWallet_one ..)

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

private theorem cell_0_0 : primeWallet 7 (0,0) ≤ (1 : ℚ) := ineligible (p := 1) rfl (by decide)

private theorem cell_0_1 : primeWallet 7 (0,1) ≤ (1090027077/1000000000 : ℚ) := cell_bound (p := 13) rfl (by norm_num) (by decide +kernel)

private theorem cell_0_2 : primeWallet 7 (0,2) ≤ (203372631/200000000 : ℚ) := cell_bound (p := 97) rfl (by norm_num) (by decide +kernel)

private theorem cell_0_3 : primeWallet 7 (0,3) ≤ (1 : ℚ) := composite_bound (a := 5) (b := 137) rfl (by decide) (by decide)

private theorem cell_0_4 : primeWallet 7 (0,4) ≤ (1000416667/1000000000 : ℚ) := by
  apply cell_bound (p := 4801) rfl (by norm_num)
  calc
    gain 4801 * price 4801 ≤ gain 4801 * ((4801:ℚ)/(4801-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_0_5 : primeWallet 7 (0,5) ≤ (1000059503/1000000000 : ℚ) := by
  apply cell_bound (p := 33613) rfl (by norm_num)
  calc
    gain 33613 * price 33613 ≤ gain 33613 * ((33613:ℚ)/(33613-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_0_6 : primeWallet 7 (0,6) ≤ (1 : ℚ) := composite_bound (a := 17) (b := 13841) rfl (by decide) (by decide)

private theorem row_0 : (∏ j ∈ range 7, primeWallet 7 (0,j)) ≤ (5544681/5000000 : ℚ) := by
  let cells : List ℚ := (1 : ℚ) :: (1090027077/1000000000 : ℚ) :: (203372631/200000000 : ℚ) :: (1 : ℚ) :: (1000416667/1000000000 : ℚ) :: (1000059503/1000000000 : ℚ) :: (1 : ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 7, cells[j]! := by
      apply prod_le_prod (fun j _ => nonneg 0 j)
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
    _ ≤ _ := by decide +kernel

private theorem cell_1_0 : primeWallet 7 (1,0) ≤ (1 : ℚ) := ineligible (p := 3) rfl (by decide)

private theorem cell_1_1 : primeWallet 7 (1,1) ≤ (1 : ℚ) := ineligible (p := 27) rfl (by decide)

private theorem cell_1_2 : primeWallet 7 (1,2) ≤ (1 : ℚ) := ineligible (p := 195) rfl (by decide)

private theorem cell_1_3 : primeWallet 7 (1,3) ≤ (1 : ℚ) := ineligible (p := 1371) rfl (by decide)

private theorem cell_1_4 : primeWallet 7 (1,4) ≤ (1 : ℚ) := ineligible (p := 9603) rfl (by decide)

private theorem cell_1_5 : primeWallet 7 (1,5) ≤ (1 : ℚ) := ineligible (p := 67227) rfl (by decide)

private theorem cell_1_6 : primeWallet 7 (1,6) ≤ (1 : ℚ) := ineligible (p := 470595) rfl (by decide)

private theorem row_1 : (∏ j ∈ range 7, primeWallet 7 (1,j)) ≤ (1 : ℚ) := by
  let cells : List ℚ := (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 7, cells[j]! := by
      apply prod_le_prod (fun j _ => nonneg 1 j)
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
    _ ≤ _ := by decide +kernel

private theorem cell_2_0 : primeWallet 7 (2,0) ≤ (1 : ℚ) := ineligible (p := 7) rfl (by decide)

private theorem cell_2_1 : primeWallet 7 (2,1) ≤ (1 : ℚ) := composite_bound (a := 5) (b := 11) rfl (by decide) (by decide)

private theorem cell_2_2 : primeWallet 7 (2,2) ≤ (1 : ℚ) := composite_bound (a := 17) (b := 23) rfl (by decide) (by decide)

private theorem cell_2_3 : primeWallet 7 (2,3) ≤ (1 : ℚ) := composite_bound (a := 13) (b := 211) rfl (by decide) (by decide)

private theorem cell_2_4 : primeWallet 7 (2,4) ≤ (200020827/200000000 : ℚ) := by
  apply cell_bound (p := 19207) rfl (by norm_num)
  calc
    gain 19207 * price 19207 ≤ gain 19207 * ((19207:ℚ)/(19207-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_2_5 : primeWallet 7 (2,5) ≤ (1 : ℚ) := composite_bound (a := 5) (b := 26891) rfl (by decide) (by decide)

private theorem cell_2_6 : primeWallet 7 (2,6) ≤ (1 : ℚ) := composite_bound (a := 31) (b := 30361) rfl (by decide) (by decide)

private theorem row_2 : (∏ j ∈ range 7, primeWallet 7 (2,j)) ≤ (50005207/50000000 : ℚ) := by
  let cells : List ℚ := (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (200020827/200000000 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 7, cells[j]! := by
      apply prod_le_prod (fun j _ => nonneg 2 j)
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
    _ ≤ _ := by decide +kernel

private theorem cell_3_0 : primeWallet 7 (3,0) ≤ (1 : ℚ) := ineligible (p := 15) rfl (by decide)

private theorem cell_3_1 : primeWallet 7 (3,1) ≤ (1 : ℚ) := ineligible (p := 111) rfl (by decide)

private theorem cell_3_2 : primeWallet 7 (3,2) ≤ (1 : ℚ) := ineligible (p := 783) rfl (by decide)

private theorem cell_3_3 : primeWallet 7 (3,3) ≤ (1 : ℚ) := ineligible (p := 5487) rfl (by decide)

private theorem cell_3_4 : primeWallet 7 (3,4) ≤ (1 : ℚ) := ineligible (p := 38415) rfl (by decide)

private theorem cell_3_5 : primeWallet 7 (3,5) ≤ (1 : ℚ) := ineligible (p := 268911) rfl (by decide)

private theorem cell_3_6 : primeWallet 7 (3,6) ≤ (1 : ℚ) := ineligible (p := 1882383) rfl (by decide)

private theorem row_3 : (∏ j ∈ range 7, primeWallet 7 (3,j)) ≤ (1 : ℚ) := by
  let cells : List ℚ := (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 7, cells[j]! := by
      apply prod_le_prod (fun j _ => nonneg 3 j)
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
    _ ≤ _ := by decide +kernel

private theorem cell_4_0 : primeWallet 7 (4,0) ≤ (52587871/50000000 : ℚ) := cell_bound (p := 31) rfl (by norm_num) (by decide +kernel)

private theorem cell_4_1 : primeWallet 7 (4,1) ≤ (1005612341/1000000000 : ℚ) := cell_bound (p := 223) rfl (by norm_num) (by decide +kernel)

private theorem cell_4_2 : primeWallet 7 (4,2) ≤ (50063857/50000000 : ℚ) := by
  apply cell_bound (p := 1567) rfl (by norm_num)
  calc
    gain 1567 * price 1567 ≤ gain 1567 * ((1567:ℚ)/(1567-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_4_3 : primeWallet 7 (4,3) ≤ (1 : ℚ) := composite_bound (a := 5) (b := 2195) rfl (by decide) (by decide)

private theorem cell_4_4 : primeWallet 7 (4,4) ≤ (62501627/62500000 : ℚ) := by
  apply cell_bound (p := 76831) rfl (by norm_num)
  calc
    gain 76831 * price 76831 ≤ gain 76831 * ((76831:ℚ)/(76831-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_4_5 : primeWallet 7 (4,5) ≤ (1 : ℚ) := composite_bound (a := 11) (b := 48893) rfl (by decide) (by decide)

private theorem cell_4_6 : primeWallet 7 (4,6) ≤ (250000133/250000000 : ℚ) := by
  apply cell_bound (p := 3764767) rfl (by norm_num)
  calc
    gain 3764767 * price 3764767 ≤ gain 3764767 * ((3764767:ℚ)/(3764767-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem row_4 : (∏ j ∈ range 7, primeWallet 7 (4,j)) ≤ (26475979/25000000 : ℚ) := by
  let cells : List ℚ := (52587871/50000000 : ℚ) :: (1005612341/1000000000 : ℚ) :: (50063857/50000000 : ℚ) :: (1 : ℚ) :: (62501627/62500000 : ℚ) :: (1 : ℚ) :: (250000133/250000000 : ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 7, cells[j]! := by
      apply prod_le_prod (fun j _ => nonneg 4 j)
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
    _ ≤ _ := by decide +kernel

private theorem cell_5_0 : primeWallet 7 (5,0) ≤ (1 : ℚ) := ineligible (p := 63) rfl (by decide)

private theorem cell_5_1 : primeWallet 7 (5,1) ≤ (1 : ℚ) := ineligible (p := 447) rfl (by decide)

private theorem cell_5_2 : primeWallet 7 (5,2) ≤ (1 : ℚ) := ineligible (p := 3135) rfl (by decide)

private theorem cell_5_3 : primeWallet 7 (5,3) ≤ (1 : ℚ) := ineligible (p := 21951) rfl (by decide)

private theorem cell_5_4 : primeWallet 7 (5,4) ≤ (1 : ℚ) := ineligible (p := 153663) rfl (by decide)

private theorem cell_5_5 : primeWallet 7 (5,5) ≤ (1 : ℚ) := ineligible (p := 1075647) rfl (by decide)

private theorem cell_5_6 : primeWallet 7 (5,6) ≤ (1 : ℚ) := ineligible (p := 7529535) rfl (by decide)

private theorem row_5 : (∏ j ∈ range 7, primeWallet 7 (5,j)) ≤ (1 : ℚ) := by
  let cells : List ℚ := (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 7, cells[j]! := by
      apply prod_le_prod (fun j _ => nonneg 5 j)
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
    _ ≤ _ := by decide +kernel

private theorem cell_6_0 : primeWallet 7 (6,0) ≤ (126200441/125000000 : ℚ) := cell_bound (p := 127) rfl (by norm_num) (by decide +kernel)

private theorem cell_6_1 : primeWallet 7 (6,1) ≤ (1 : ℚ) := composite_bound (a := 5) (b := 179) rfl (by decide) (by decide)

private theorem cell_6_2 : primeWallet 7 (6,2) ≤ (50015949/50000000 : ℚ) := by
  apply cell_bound (p := 6271) rfl (by norm_num)
  calc
    gain 6271 * price 6271 ≤ gain 6271 * ((6271:ℚ)/(6271-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_6_3 : primeWallet 7 (6,3) ≤ (1 : ℚ) := composite_bound (a := 43) (b := 1021) rfl (by decide) (by decide)

private theorem cell_6_4 : primeWallet 7 (6,4) ≤ (1 : ℚ) := composite_bound (a := 233) (b := 1319) rfl (by decide) (by decide)

private theorem cell_6_5 : primeWallet 7 (6,5) ≤ (1 : ℚ) := composite_bound (a := 5) (b := 430259) rfl (by decide) (by decide)

private theorem cell_6_6 : primeWallet 7 (6,6) ≤ (1 : ℚ) := composite_bound (a := 281) (b := 53591) rfl (by decide) (by decide)

private theorem row_6 : (∏ j ∈ range 7, primeWallet 7 (6,j)) ≤ (50496279/50000000 : ℚ) := by
  let cells : List ℚ := (126200441/125000000 : ℚ) :: (1 : ℚ) :: (50015949/50000000 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 7, cells[j]! := by
      apply prod_le_prod (fun j _ => nonneg 6 j)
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
    _ ≤ _ := by decide +kernel

private theorem cell_7_0 : primeWallet 7 (7,0) ≤ (1 : ℚ) := ineligible (p := 255) rfl (by decide)

private theorem cell_7_1 : primeWallet 7 (7,1) ≤ (1 : ℚ) := ineligible (p := 1791) rfl (by decide)

private theorem cell_7_2 : primeWallet 7 (7,2) ≤ (1 : ℚ) := ineligible (p := 12543) rfl (by decide)

private theorem cell_7_3 : primeWallet 7 (7,3) ≤ (1 : ℚ) := ineligible (p := 87807) rfl (by decide)

private theorem cell_7_4 : primeWallet 7 (7,4) ≤ (1 : ℚ) := ineligible (p := 614655) rfl (by decide)

private theorem cell_7_5 : primeWallet 7 (7,5) ≤ (1 : ℚ) := ineligible (p := 4302591) rfl (by decide)

private theorem cell_7_6 : primeWallet 7 (7,6) ≤ (1 : ℚ) := ineligible (p := 30118143) rfl (by decide)

private theorem row_7 : (∏ j ∈ range 7, primeWallet 7 (7,j)) ≤ (1 : ℚ) := by
  let cells : List ℚ := (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 7, cells[j]! := by
      apply prod_le_prod (fun j _ => nonneg 7 j)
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
    _ ≤ _ := by decide +kernel

private theorem cell_8_0 : primeWallet 7 (8,0) ≤ (1 : ℚ) := composite_bound (a := 7) (b := 73) rfl (by decide) (by decide)

private theorem cell_8_1 : primeWallet 7 (8,1) ≤ (250139587/250000000 : ℚ) := by
  apply cell_bound (p := 3583) rfl (by norm_num)
  calc
    gain 3583 * price 3583 ≤ gain 3583 * ((3583:ℚ)/(3583-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_8_2 : primeWallet 7 (8,2) ≤ (500039863/500000000 : ℚ) := by
  apply cell_bound (p := 25087) rfl (by norm_num)
  calc
    gain 25087 * price 25087 ≤ gain 25087 * ((25087:ℚ)/(25087-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_8_3 : primeWallet 7 (8,3) ≤ (1 : ℚ) := composite_bound (a := 5) (b := 35123) rfl (by decide) (by decide)

private theorem cell_8_4 : primeWallet 7 (8,4) ≤ (1000001627/1000000000 : ℚ) := by
  apply cell_bound (p := 1229311) rfl (by norm_num)
  calc
    gain 1229311 * price 1229311 ≤ gain 1229311 * ((1229311:ℚ)/(1229311-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_8_5 : primeWallet 7 (8,5) ≤ (1 : ℚ) := composite_bound (a := 47) (b := 183089) rfl (by decide) (by decide)

private theorem cell_8_6 : primeWallet 7 (8,6) ≤ (1 : ℚ) := composite_bound (a := 17) (b := 3543311) rfl (by decide) (by decide)

private theorem row_8 : (∏ j ∈ range 7, primeWallet 7 (8,j)) ≤ (4002559/4000000 : ℚ) := by
  let cells : List ℚ := (1 : ℚ) :: (250139587/250000000 : ℚ) :: (500039863/500000000 : ℚ) :: (1 : ℚ) :: (1000001627/1000000000 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 7, cells[j]! := by
      apply prod_le_prod (fun j _ => nonneg 8 j)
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
    _ ≤ _ := by decide +kernel

private theorem cell_9_0 : primeWallet 7 (9,0) ≤ (1 : ℚ) := ineligible (p := 1023) rfl (by decide)

private theorem cell_9_1 : primeWallet 7 (9,1) ≤ (1 : ℚ) := ineligible (p := 7167) rfl (by decide)

private theorem cell_9_2 : primeWallet 7 (9,2) ≤ (1 : ℚ) := ineligible (p := 50175) rfl (by decide)

private theorem cell_9_3 : primeWallet 7 (9,3) ≤ (1 : ℚ) := ineligible (p := 351231) rfl (by decide)

private theorem cell_9_4 : primeWallet 7 (9,4) ≤ (1 : ℚ) := ineligible (p := 2458623) rfl (by decide)

private theorem cell_9_5 : primeWallet 7 (9,5) ≤ (1 : ℚ) := ineligible (p := 17210367) rfl (by decide)

private theorem cell_9_6 : primeWallet 7 (9,6) ≤ (1 : ℚ) := ineligible (p := 120472575) rfl (by decide)

private theorem row_9 : (∏ j ∈ range 7, primeWallet 7 (9,j)) ≤ (1 : ℚ) := by
  let cells : List ℚ := (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 7, cells[j]! := by
      apply prod_le_prod (fun j _ => nonneg 9 j)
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
    _ ≤ _ := by decide +kernel

private theorem cell_10_0 : primeWallet 7 (10,0) ≤ (1 : ℚ) := composite_bound (a := 23) (b := 89) rfl (by decide) (by decide)

private theorem cell_10_1 : primeWallet 7 (10,1) ≤ (1 : ℚ) := composite_bound (a := 5) (b := 2867) rfl (by decide) (by decide)

private theorem cell_10_2 : primeWallet 7 (10,2) ≤ (1 : ℚ) := composite_bound (a := 17) (b := 5903) rfl (by decide) (by decide)

private theorem cell_10_3 : primeWallet 7 (10,3) ≤ (1 : ℚ) := composite_bound (a := 719) (b := 977) rfl (by decide) (by decide)

private theorem cell_10_4 : primeWallet 7 (10,4) ≤ (1 : ℚ) := composite_bound (a := 71) (b := 69257) rfl (by decide) (by decide)

private theorem cell_10_5 : primeWallet 7 (10,5) ≤ (1 : ℚ) := composite_bound (a := 5) (b := 6884147) rfl (by decide) (by decide)

private theorem cell_10_6 : primeWallet 7 (10,6) ≤ (1 : ℚ) := composite_bound (a := 41) (b := 5876711) rfl (by decide) (by decide)

private theorem row_10 : (∏ j ∈ range 7, primeWallet 7 (10,j)) ≤ (1 : ℚ) := by
  let cells : List ℚ := (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 7, cells[j]! := by
      apply prod_le_prod (fun j _ => nonneg 10 j)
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
    _ ≤ _ := by decide +kernel

private theorem cell_11_0 : primeWallet 7 (11,0) ≤ (1 : ℚ) := ineligible (p := 4095) rfl (by decide)

private theorem cell_11_1 : primeWallet 7 (11,1) ≤ (1 : ℚ) := ineligible (p := 28671) rfl (by decide)

private theorem cell_11_2 : primeWallet 7 (11,2) ≤ (1 : ℚ) := ineligible (p := 200703) rfl (by decide)

private theorem cell_11_3 : primeWallet 7 (11,3) ≤ (1 : ℚ) := ineligible (p := 1404927) rfl (by decide)

private theorem cell_11_4 : primeWallet 7 (11,4) ≤ (1 : ℚ) := ineligible (p := 9834495) rfl (by decide)

private theorem cell_11_5 : primeWallet 7 (11,5) ≤ (1 : ℚ) := ineligible (p := 68841471) rfl (by decide)

private theorem cell_11_6 : primeWallet 7 (11,6) ≤ (1 : ℚ) := ineligible (p := 481890303) rfl (by decide)

private theorem row_11 : (∏ j ∈ range 7, primeWallet 7 (11,j)) ≤ (1 : ℚ) := by
  let cells : List ℚ := (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 7, cells[j]! := by
      apply prod_le_prod (fun j _ => nonneg 11 j)
      intro j hj
      have bound := mem_range.mp hj
      interval_cases j
      · exact cell_11_0
      · exact cell_11_1
      · exact cell_11_2
      · exact cell_11_3
      · exact cell_11_4
      · exact cell_11_5
      · exact cell_11_6
    _ ≤ _ := by decide +kernel

private theorem cell_12_0 : primeWallet 7 (12,0) ≤ (1000244201/1000000000 : ℚ) := by
  apply cell_bound (p := 8191) rfl (by norm_num)
  calc
    gain 8191 * price 8191 ≤ gain 8191 * ((8191:ℚ)/(8191-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_12_1 : primeWallet 7 (12,1) ≤ (1 : ℚ) := composite_bound (a := 11) (b := 5213) rfl (by decide) (by decide)

private theorem cell_12_2 : primeWallet 7 (12,2) ≤ (1000004983/1000000000 : ℚ) := by
  apply cell_bound (p := 401407) rfl (by norm_num)
  calc
    gain 401407 * price 401407 ≤ gain 401407 * ((401407:ℚ)/(401407-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_12_3 : primeWallet 7 (12,3) ≤ (1 : ℚ) := composite_bound (a := 5) (b := 561971) rfl (by decide) (by decide)

private theorem cell_12_4 : primeWallet 7 (12,4) ≤ (1 : ℚ) := composite_bound (a := 1193) (b := 16487) rfl (by decide) (by decide)

private theorem cell_12_5 : primeWallet 7 (12,5) ≤ (1 : ℚ) := composite_bound (a := 349) (b := 394507) rfl (by decide) (by decide)

private theorem cell_12_6 : primeWallet 7 (12,6) ≤ (1 : ℚ) := composite_bound (a := 31) (b := 31089697) rfl (by decide) (by decide)

private theorem row_12 : (∏ j ∈ range 7, primeWallet 7 (12,j)) ≤ (100024919/100000000 : ℚ) := by
  let cells : List ℚ := (1000244201/1000000000 : ℚ) :: (1 : ℚ) :: (1000004983/1000000000 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 7, cells[j]! := by
      apply prod_le_prod (fun j _ => nonneg 12 j)
      intro j hj
      have bound := mem_range.mp hj
      interval_cases j
      · exact cell_12_0
      · exact cell_12_1
      · exact cell_12_2
      · exact cell_12_3
      · exact cell_12_4
      · exact cell_12_5
      · exact cell_12_6
    _ ≤ _ := by decide +kernel

theorem seven_box : (∏ x ∈ range 13 ×ˢ range 7, primeWallet 7 x) < (1188/1000 : ℚ) := by
  rw [prod_product]
  let bounds : List ℚ := (5544681/5000000 : ℚ) :: (1 : ℚ) :: (50005207/50000000 : ℚ) :: (1 : ℚ) :: (26475979/25000000 : ℚ) :: (1 : ℚ) :: (50496279/50000000 : ℚ) :: (1 : ℚ) :: (4002559/4000000 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (100024919/100000000 : ℚ) :: []
  calc
    _ ≤ ∏ i ∈ range 13, bounds[i]! := by
      apply prod_le_prod (fun i _ => prod_nonneg (fun j _ => nonneg i j))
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
      · exact row_11
      · exact row_12
    _ < _ := by decide +kernel

end SquareCore
