import GridBasics
import Caps
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Finite terminal products on the 2,5-smooth grid, restricted to ordinary
primes congruent to one modulo three. Each composite cell uses an explicit
factorization. The remaining cell bounds are exact rational inequalities. -/
namespace CoreTwoFive
open Finset SevenForce

def gridFiveValue (x : ℕ × ℕ) : ℕ := 2^(x.1+1)*5^x.2

def goodWallet (x : ℕ × ℕ) : ℚ :=
  let p := gridFiveValue x - 1
  if 5 < p ∧ p % 3 = 1 ∧ p.Prime then gain p * price p else 1

theorem goodWallet_one (x : ℕ × ℕ) : 1 ≤ goodWallet x := by
  unfold goodWallet
  dsimp only
  split_ifs with h
  · obtain ⟨big,_,_⟩ := h
    have pos : (0:ℚ) < (gridFiveValue x - 1 : ℕ) := by exact_mod_cast (show 0 < gridFiveValue x - 1 by omega)
    have base : 1 ≤ gain (gridFiveValue x-1) := (le_div_iff₀ pos).mpr (by linarith)
    exact one_le_mul_of_one_le_of_one_le base (price_one _ (by omega))
  · rfl

private theorem wallet_nonneg (x : ℕ × ℕ) : 0 ≤ goodWallet x := zero_le_one.trans (goodWallet_one x)

private theorem composite_bound {i j a b : ℕ} (h : a*b = gridFiveValue (i,j)-1)
    (ha : a ≠ 1) (hb : b ≠ 1) : goodWallet (i,j) ≤ 1 := by
  have hc := Nat.not_prime_of_mul_eq h ha hb
  simp [goodWallet, hc]

private theorem ineligible {i j p : ℕ} (h : gridFiveValue (i,j)-1 = p)
    (bad : ¬(5 < p ∧ p % 3 = 1)) : goodWallet (i,j) ≤ 1 := by
  have bad' : ¬(5 < p ∧ p % 3 = 1 ∧ p.Prime) := fun h => bad ⟨h.1,h.2.1⟩
  simp [goodWallet,h,bad']

private theorem cell_bound {i j p : ℕ} {c : ℚ} (h : gridFiveValue (i,j)-1 = p)
    (hb : 1 ≤ c) (hg : gain p * price p ≤ c) : goodWallet (i,j) ≤ c := by
  simp only [goodWallet, h]
  split_ifs <;> assumption

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

private theorem cell_0_0 : goodWallet (0,0) ≤ (1 : ℚ) := ineligible (p := 1) rfl (by decide)

private theorem cell_0_1 : goodWallet (0,1) ≤ (1 : ℚ) := ineligible (p := 9) rfl (by decide)

private theorem cell_0_2 : goodWallet (0,2) ≤ (1 : ℚ) := composite_bound (a := 7) (b := 7) rfl (by decide) (by decide)

private theorem cell_0_3 : goodWallet (0,3) ≤ (1 : ℚ) := ineligible (p := 249) rfl (by decide)

private theorem cell_0_4 : goodWallet (0,4) ≤ (200320513/200000000 : ℚ) := by
  apply cell_bound (p := 1249) rfl (by norm_num)
  calc
    gain 1249 * price 1249 ≤ gain 1249 * ((1249:ℚ)/(1249-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_0_5 : goodWallet (0,5) ≤ (1 : ℚ) := ineligible (p := 6249) rfl (by decide)

private theorem cell_0_6 : goodWallet (0,6) ≤ (200012801/200000000 : ℚ) := by
  apply cell_bound (p := 31249) rfl (by norm_num)
  calc
    gain 31249 * price 31249 ≤ gain 31249 * ((31249:ℚ)/(31249-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem row_0 : (∏ j ∈ range 7, goodWallet (0,j)) ≤ (25041667/25000000 : ℚ) := by
  let cells : List ℚ := (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (200320513/200000000 : ℚ) :: (1 : ℚ) :: (200012801/200000000 : ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 7, cells[j]! := by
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
    _ ≤ _ := by decide +kernel

private theorem cell_1_0 : goodWallet (1,0) ≤ (1 : ℚ) := ineligible (p := 3) rfl (by decide)

private theorem cell_1_1 : goodWallet (1,1) ≤ (27451/25000 : ℚ) := cell_bound (p := 19) rfl (by norm_num) (by decide +kernel)

private theorem cell_1_2 : goodWallet (1,2) ≤ (1 : ℚ) := ineligible (p := 99) rfl (by decide)

private theorem cell_1_3 : goodWallet (1,3) ≤ (200803213/200000000 : ℚ) := cell_bound (p := 499) rfl (by norm_num) (by decide +kernel)

private theorem cell_1_4 : goodWallet (1,4) ≤ (1 : ℚ) := ineligible (p := 2499) rfl (by decide)

private theorem cell_1_5 : goodWallet (1,5) ≤ (1 : ℚ) := composite_bound (a := 29) (b := 431) rfl (by decide) (by decide)

private theorem cell_1_6 : goodWallet (1,6) ≤ (1 : ℚ) := ineligible (p := 62499) rfl (by decide)

private theorem row_1 : (∏ j ∈ range 7, goodWallet (1,j)) ≤ (110244981/100000000 : ℚ) := by
  let cells : List ℚ := (1 : ℚ) :: (27451/25000 : ℚ) :: (1 : ℚ) :: (200803213/200000000 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 7, cells[j]! := by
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
    _ ≤ _ := by decide +kernel

private theorem cell_2_0 : goodWallet (2,0) ≤ (622873143/500000000 : ℚ) := cell_bound (p := 7) rfl (by norm_num) (by decide +kernel)

private theorem cell_2_1 : goodWallet (2,1) ≤ (1 : ℚ) := ineligible (p := 39) rfl (by decide)

private theorem cell_2_2 : goodWallet (2,2) ≤ (504202513/500000000 : ℚ) := cell_bound (p := 199) rfl (by norm_num) (by decide +kernel)

private theorem cell_2_3 : goodWallet (2,3) ≤ (1 : ℚ) := ineligible (p := 999) rfl (by decide)

private theorem cell_2_4 : goodWallet (2,4) ≤ (1000400161/1000000000 : ℚ) := by
  apply cell_bound (p := 4999) rfl (by norm_num)
  calc
    gain 4999 * price 4999 ≤ gain 4999 * ((4999:ℚ)/(4999-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_2_5 : goodWallet (2,5) ≤ (1 : ℚ) := ineligible (p := 24999) rfl (by decide)

private theorem cell_2_6 : goodWallet (2,6) ≤ (1 : ℚ) := composite_bound (a := 7) (b := 17857) rfl (by decide) (by decide)

private theorem row_2 : (∏ j ∈ range 7, goodWallet (2,j)) ≤ (125671951/100000000 : ℚ) := by
  let cells : List ℚ := (622873143/500000000 : ℚ) :: (1 : ℚ) :: (504202513/500000000 : ℚ) :: (1 : ℚ) :: (1000400161/1000000000 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 7, cells[j]! := by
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
    _ ≤ _ := by decide +kernel

private theorem cell_3_0 : goodWallet (3,0) ≤ (1 : ℚ) := ineligible (p := 15) rfl (by decide)

private theorem cell_3_1 : goodWallet (3,1) ≤ (1023456203/1000000000 : ℚ) := cell_bound (p := 79) rfl (by norm_num) (by decide +kernel)

private theorem cell_3_2 : goodWallet (3,2) ≤ (1 : ℚ) := ineligible (p := 399) rfl (by decide)

private theorem cell_3_3 : goodWallet (3,3) ≤ (500500501/500000000 : ℚ) := by
  apply cell_bound (p := 1999) rfl (by norm_num)
  calc
    gain 1999 * price 1999 ≤ gain 1999 * ((1999:ℚ)/(1999-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_3_4 : goodWallet (3,4) ≤ (1 : ℚ) := ineligible (p := 9999) rfl (by decide)

private theorem cell_3_5 : goodWallet (3,5) ≤ (500020001/500000000 : ℚ) := by
  apply cell_bound (p := 49999) rfl (by norm_num)
  calc
    gain 49999 * price 49999 ≤ gain 49999 * ((49999:ℚ)/(49999-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_3_6 : goodWallet (3,6) ≤ (1 : ℚ) := ineligible (p := 249999) rfl (by decide)

private theorem row_3 : (∏ j ∈ range 7, goodWallet (3,j)) ≤ (102452167/100000000 : ℚ) := by
  let cells : List ℚ := (1 : ℚ) :: (1023456203/1000000000 : ℚ) :: (1 : ℚ) :: (500500501/500000000 : ℚ) :: (1 : ℚ) :: (500020001/500000000 : ℚ) :: (1 : ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 7, cells[j]! := by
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
    _ ≤ _ := by decide +kernel

private theorem cell_4_0 : goodWallet (4,0) ≤ (52587871/50000000 : ℚ) := cell_bound (p := 31) rfl (by norm_num) (by decide +kernel)

private theorem cell_4_1 : goodWallet (4,1) ≤ (1 : ℚ) := ineligible (p := 159) rfl (by decide)

private theorem cell_4_2 : goodWallet (4,2) ≤ (1 : ℚ) := composite_bound (a := 17) (b := 47) rfl (by decide) (by decide)

private theorem cell_4_3 : goodWallet (4,3) ≤ (1 : ℚ) := ineligible (p := 3999) rfl (by decide)

private theorem cell_4_4 : goodWallet (4,4) ≤ (1 : ℚ) := composite_bound (a := 7) (b := 2857) rfl (by decide) (by decide)

private theorem cell_4_5 : goodWallet (4,5) ≤ (1 : ℚ) := ineligible (p := 99999) rfl (by decide)

private theorem cell_4_6 : goodWallet (4,6) ≤ (1 : ℚ) := composite_bound (a := 31) (b := 16129) rfl (by decide) (by decide)

private theorem row_4 : (∏ j ∈ range 7, goodWallet (4,j)) ≤ (52587871/50000000 : ℚ) := by
  let cells : List ℚ := (52587871/50000000 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 7, cells[j]! := by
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
    _ ≤ _ := by decide +kernel

private theorem cell_5_0 : goodWallet (5,0) ≤ (1 : ℚ) := ineligible (p := 63) rfl (by decide)

private theorem cell_5_1 : goodWallet (5,1) ≤ (1 : ℚ) := composite_bound (a := 11) (b := 29) rfl (by decide) (by decide)

private theorem cell_5_2 : goodWallet (5,2) ≤ (1 : ℚ) := ineligible (p := 1599) rfl (by decide)

private theorem cell_5_3 : goodWallet (5,3) ≤ (1 : ℚ) := composite_bound (a := 19) (b := 421) rfl (by decide) (by decide)

private theorem cell_5_4 : goodWallet (5,4) ≤ (1 : ℚ) := ineligible (p := 39999) rfl (by decide)

private theorem cell_5_5 : goodWallet (5,5) ≤ (1000010001/1000000000 : ℚ) := by
  apply cell_bound (p := 199999) rfl (by norm_num)
  calc
    gain 199999 * price 199999 ≤ gain 199999 * ((199999:ℚ)/(199999-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_5_6 : goodWallet (5,6) ≤ (1 : ℚ) := ineligible (p := 999999) rfl (by decide)

private theorem row_5 : (∏ j ∈ range 7, goodWallet (5,j)) ≤ (100001001/100000000 : ℚ) := by
  let cells : List ℚ := (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1000010001/1000000000 : ℚ) :: (1 : ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 7, cells[j]! := by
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
    _ ≤ _ := by decide +kernel

private theorem cell_6_0 : goodWallet (6,0) ≤ (126200441/125000000 : ℚ) := cell_bound (p := 127) rfl (by norm_num) (by decide +kernel)

private theorem cell_6_1 : goodWallet (6,1) ≤ (1 : ℚ) := ineligible (p := 639) rfl (by decide)

private theorem cell_6_2 : goodWallet (6,2) ≤ (1 : ℚ) := composite_bound (a := 7) (b := 457) rfl (by decide) (by decide)

private theorem cell_6_3 : goodWallet (6,3) ≤ (1 : ℚ) := ineligible (p := 15999) rfl (by decide)

private theorem cell_6_4 : goodWallet (6,4) ≤ (1000025001/1000000000 : ℚ) := by
  apply cell_bound (p := 79999) rfl (by norm_num)
  calc
    gain 79999 * price 79999 ≤ gain 79999 * ((79999:ℚ)/(79999-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_6_5 : goodWallet (6,5) ≤ (1 : ℚ) := ineligible (p := 399999) rfl (by decide)

private theorem cell_6_6 : goodWallet (6,6) ≤ (1 : ℚ) := composite_bound (a := 17) (b := 117647) rfl (by decide) (by decide)

private theorem row_6 : (∏ j ∈ range 7, goodWallet (6,j)) ≤ (100962877/100000000 : ℚ) := by
  let cells : List ℚ := (126200441/125000000 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1000025001/1000000000 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 7, cells[j]! := by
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
    _ ≤ _ := by decide +kernel

private theorem cell_7_0 : goodWallet (7,0) ≤ (1 : ℚ) := ineligible (p := 255) rfl (by decide)

private theorem cell_7_1 : goodWallet (7,1) ≤ (500782473/500000000 : ℚ) := by
  apply cell_bound (p := 1279) rfl (by norm_num)
  calc
    gain 1279 * price 1279 ≤ gain 1279 * ((1279:ℚ)/(1279-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_7_2 : goodWallet (7,2) ≤ (1 : ℚ) := ineligible (p := 6399) rfl (by decide)

private theorem cell_7_3 : goodWallet (7,3) ≤ (1 : ℚ) := composite_bound (a := 11) (b := 2909) rfl (by decide) (by decide)

private theorem cell_7_4 : goodWallet (7,4) ≤ (1 : ℚ) := ineligible (p := 159999) rfl (by decide)

private theorem cell_7_5 : goodWallet (7,5) ≤ (1000002501/1000000000 : ℚ) := by
  apply cell_bound (p := 799999) rfl (by norm_num)
  calc
    gain 799999 * price 799999 ≤ gain 799999 * ((799999:ℚ)/(799999-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_7_6 : goodWallet (7,6) ≤ (1 : ℚ) := ineligible (p := 3999999) rfl (by decide)

private theorem row_7 : (∏ j ∈ range 7, goodWallet (7,j)) ≤ (50078373/50000000 : ℚ) := by
  let cells : List ℚ := (1 : ℚ) :: (500782473/500000000 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1000002501/1000000000 : ℚ) :: (1 : ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 7, cells[j]! := by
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
    _ ≤ _ := by decide +kernel

private theorem cell_8_0 : goodWallet (8,0) ≤ (1 : ℚ) := composite_bound (a := 7) (b := 73) rfl (by decide) (by decide)

private theorem cell_8_1 : goodWallet (8,1) ≤ (1 : ℚ) := ineligible (p := 2559) rfl (by decide)

private theorem cell_8_2 : goodWallet (8,2) ≤ (40006251/40000000 : ℚ) := by
  apply cell_bound (p := 12799) rfl (by norm_num)
  calc
    gain 12799 * price 12799 ≤ gain 12799 * ((12799:ℚ)/(12799-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_8_3 : goodWallet (8,3) ≤ (1 : ℚ) := ineligible (p := 63999) rfl (by decide)

private theorem cell_8_4 : goodWallet (8,4) ≤ (1 : ℚ) := composite_bound (a := 23) (b := 13913) rfl (by decide) (by decide)

private theorem cell_8_5 : goodWallet (8,5) ≤ (1 : ℚ) := ineligible (p := 1599999) rfl (by decide)

private theorem cell_8_6 : goodWallet (8,6) ≤ (1 : ℚ) := composite_bound (a := 7) (b := 1142857) rfl (by decide) (by decide)

private theorem row_8 : (∏ j ∈ range 7, goodWallet (8,j)) ≤ (25003907/25000000 : ℚ) := by
  let cells : List ℚ := (1 : ℚ) :: (1 : ℚ) :: (40006251/40000000 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 7, cells[j]! := by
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
    _ ≤ _ := by decide +kernel

private theorem cell_9_0 : goodWallet (9,0) ≤ (1 : ℚ) := ineligible (p := 1023) rfl (by decide)

private theorem cell_9_1 : goodWallet (9,1) ≤ (500195389/500000000 : ℚ) := by
  apply cell_bound (p := 5119) rfl (by norm_num)
  calc
    gain 5119 * price 5119 ≤ gain 5119 * ((5119:ℚ)/(5119-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_9_2 : goodWallet (9,2) ≤ (1 : ℚ) := ineligible (p := 25599) rfl (by decide)

private theorem cell_9_3 : goodWallet (9,3) ≤ (1 : ℚ) := composite_bound (a := 31) (b := 4129) rfl (by decide) (by decide)

private theorem cell_9_4 : goodWallet (9,4) ≤ (1 : ℚ) := ineligible (p := 639999) rfl (by decide)

private theorem cell_9_5 : goodWallet (9,5) ≤ (1 : ℚ) := composite_bound (a := 11) (b := 290909) rfl (by decide) (by decide)

private theorem cell_9_6 : goodWallet (9,6) ≤ (1 : ℚ) := ineligible (p := 15999999) rfl (by decide)

private theorem row_9 : (∏ j ∈ range 7, goodWallet (9,j)) ≤ (50019539/50000000 : ℚ) := by
  let cells : List ℚ := (1 : ℚ) :: (500195389/500000000 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 7, cells[j]! := by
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
    _ ≤ _ := by decide +kernel

private theorem cell_10_0 : goodWallet (10,0) ≤ (1 : ℚ) := composite_bound (a := 23) (b := 89) rfl (by decide) (by decide)

private theorem cell_10_1 : goodWallet (10,1) ≤ (1 : ℚ) := ineligible (p := 10239) rfl (by decide)

private theorem cell_10_2 : goodWallet (10,2) ≤ (200007813/200000000 : ℚ) := by
  apply cell_bound (p := 51199) rfl (by norm_num)
  calc
    gain 51199 * price 51199 ≤ gain 51199 * ((51199:ℚ)/(51199-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_10_3 : goodWallet (10,3) ≤ (1 : ℚ) := ineligible (p := 255999) rfl (by decide)

private theorem cell_10_4 : goodWallet (10,4) ≤ (1 : ℚ) := composite_bound (a := 7) (b := 182857) rfl (by decide) (by decide)

private theorem cell_10_5 : goodWallet (10,5) ≤ (1 : ℚ) := ineligible (p := 6399999) rfl (by decide)

private theorem cell_10_6 : goodWallet (10,6) ≤ (1 : ℚ) := composite_bound (a := 263) (b := 121673) rfl (by decide) (by decide)

private theorem row_10 : (∏ j ∈ range 7, goodWallet (10,j)) ≤ (100003907/100000000 : ℚ) := by
  let cells : List ℚ := (1 : ℚ) :: (1 : ℚ) :: (200007813/200000000 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 7, cells[j]! := by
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
    _ ≤ _ := by decide +kernel

private theorem cell_11_0 : goodWallet (11,0) ≤ (1 : ℚ) := ineligible (p := 4095) rfl (by decide)

private theorem cell_11_1 : goodWallet (11,1) ≤ (500048833/500000000 : ℚ) := by
  apply cell_bound (p := 20479) rfl (by norm_num)
  calc
    gain 20479 * price 20479 ≤ gain 20479 * ((20479:ℚ)/(20479-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_11_2 : goodWallet (11,2) ≤ (1 : ℚ) := ineligible (p := 102399) rfl (by decide)

private theorem cell_11_3 : goodWallet (11,3) ≤ (1 : ℚ) := composite_bound (a := 79) (b := 6481) rfl (by decide) (by decide)

private theorem cell_11_4 : goodWallet (11,4) ≤ (1 : ℚ) := ineligible (p := 2559999) rfl (by decide)

private theorem cell_11_5 : goodWallet (11,5) ≤ (1 : ℚ) := composite_bound (a := 2411) (b := 5309) rfl (by decide) (by decide)

private theorem cell_11_6 : goodWallet (11,6) ≤ (1 : ℚ) := ineligible (p := 63999999) rfl (by decide)

private theorem row_11 : (∏ j ∈ range 7, goodWallet (11,j)) ≤ (100009767/100000000 : ℚ) := by
  let cells : List ℚ := (1 : ℚ) :: (500048833/500000000 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 7, cells[j]! := by
      apply prod_le_prod (fun j _ => wallet_nonneg (11,j))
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

private theorem cell_12_0 : goodWallet (12,0) ≤ (1000244201/1000000000 : ℚ) := by
  apply cell_bound (p := 8191) rfl (by norm_num)
  calc
    gain 8191 * price 8191 ≤ gain 8191 * ((8191:ℚ)/(8191-1)) :=
      mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
    _ ≤ _ := by norm_num [gain]

private theorem cell_12_1 : goodWallet (12,1) ≤ (1 : ℚ) := ineligible (p := 40959) rfl (by decide)

private theorem cell_12_2 : goodWallet (12,2) ≤ (1 : ℚ) := composite_bound (a := 7) (b := 29257) rfl (by decide) (by decide)

private theorem cell_12_3 : goodWallet (12,3) ≤ (1 : ℚ) := ineligible (p := 1023999) rfl (by decide)

private theorem cell_12_4 : goodWallet (12,4) ≤ (1 : ℚ) := composite_bound (a := 719) (b := 7121) rfl (by decide) (by decide)

private theorem cell_12_5 : goodWallet (12,5) ≤ (1 : ℚ) := ineligible (p := 25599999) rfl (by decide)

private theorem cell_12_6 : goodWallet (12,6) ≤ (1 : ℚ) := composite_bound (a := 7937) (b := 16127) rfl (by decide) (by decide)

private theorem row_12 : (∏ j ∈ range 7, goodWallet (12,j)) ≤ (100024421/100000000 : ℚ) := by
  let cells : List ℚ := (1000244201/1000000000 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: []
  calc
    _ ≤ ∏ j ∈ range 7, cells[j]! := by
      apply prod_le_prod (fun j _ => wallet_nonneg (12,j))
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

theorem full_box : (∏ x ∈ range 13 ×ˢ range 7, goodWallet x) < (15136/10000 : ℚ) := by
  rw [prod_product]
  let bounds : List ℚ := (25041667/25000000 : ℚ) :: (110244981/100000000 : ℚ) :: (125671951/100000000 : ℚ) :: (102452167/100000000 : ℚ) :: (52587871/50000000 : ℚ) :: (100001001/100000000 : ℚ) :: (100962877/100000000 : ℚ) :: (50078373/50000000 : ℚ) :: (25003907/25000000 : ℚ) :: (50019539/50000000 : ℚ) :: (100003907/100000000 : ℚ) :: (100009767/100000000 : ℚ) :: (100024421/100000000 : ℚ) :: []
  calc
    _ ≤ ∏ i ∈ range 13, bounds[i]! := by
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
      · exact row_11
      · exact row_12
    _ < _ := by decide +kernel

theorem pure_box : (∏ i ∈ range 13, goodWallet (i,0)) < (13233/10000 : ℚ) := by
  let bounds : List ℚ := (1 : ℚ) :: (1 : ℚ) :: (622873143/500000000 : ℚ) :: (1 : ℚ) :: (52587871/50000000 : ℚ) :: (1 : ℚ) :: (126200441/125000000 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1 : ℚ) :: (1000244201/1000000000 : ℚ) :: []
  calc
    _ ≤ ∏ i ∈ range 13, bounds[i]! := by
      apply prod_le_prod (fun i _ => wallet_nonneg (i,0))
      intro i hi
      have small := mem_range.mp hi
      interval_cases i
      · exact cell_0_0
      · exact cell_1_0
      · exact cell_2_0
      · exact cell_3_0
      · exact cell_4_0
      · exact cell_5_0
      · exact cell_6_0
      · exact cell_7_0
      · exact cell_8_0
      · exact cell_9_0
      · exact cell_10_0
      · exact cell_11_0
      · exact cell_12_0
    _ < _ := by decide +kernel

end CoreTwoFive
