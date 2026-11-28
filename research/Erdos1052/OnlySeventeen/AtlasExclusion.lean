import AtlasCheck
import SmallPrimeCases

namespace PrimeAtlas
open Finset SevenForce CoreTwoFive PrimeCore

theorem gain_bound {a q f : ℕ} {S : Finset ℕ} (h : PrimeCore.Kernel a q f S) {b : ℚ}
    (badCap : (∏p∈PrimeCore.bad q S,cost p)≤b) (bp : 0<b) :
    (∏p∈S,gain p)<gridCap q*b := by
  have g := all_cells h.big.le ((PrimeCore.good q S).image (PrimeCore.code q))
  rw [←PrimeCore.code_product h] at g
  apply (PrimeCore.forest_bound h).trans_lt
  have split := prod_sdiff (show PrimeCore.good q S ⊆ PrimeCore.terminals q S from filter_subset ..) (f:=cost)
  change (∏p∈PrimeCore.bad q S,cost p)*(∏p∈PrimeCore.good q S,cost p)=_ at split
  rw [←split,mul_comm]
  have pos : 0≤∏p∈PrimeCore.good q S,cost p := prod_nonneg (fun p m =>
    zero_le_one.trans (cost_one (h.ordinary _ (PrimeCore.good_sub _ _ m)).2.1))
  exact (mul_le_mul_of_nonneg_left badCap pos).trans_lt (mul_lt_mul_of_pos_right g bp)

theorem exclude_checked {a q f : ℕ} {S : Finset ℕ} (h : PrimeCore.Kernel a q f S)
    (hf : 2≤f) (ne : q≠17) (cert : Checks q) : False := by
  obtain ⟨oddCheck,eightCheck,highCheck⟩ := cert
  have lo := at_least_two h
  obtain ⟨ne2,ne6⟩ := excluded_two_six h
  obtain ⟨ne3,ne10⟩ := excluded_three_ten h
  have ne4 : a≠4 := by rintro rfl; exact excluded_four h ne.symm
  have big : 1<q := by have := h.big; omega
  by_cases even : Even a
  · by_cases e : a=8
    · subst a
      have badC : (∏p∈PrimeCore.bad q S,cost p)≤eightBad q := by
        unfold eightBad
        split_ifs with e
        · exact bad_bound h
        · exact eight_bad_cap h e
      have pos : 0<eightBad q := by unfold eightBad; split_ifs <;> norm_num
      exact apply_ratio h le_rfl le_rfl big hf (gain_bound h badC pos) eightCheck
    · have ha : 12≤a := by obtain ⟨k,hk⟩ := even; omega
      have badC : (∏p∈PrimeCore.bad q S,cost p)≤highBad q := by
        unfold highBad
        split_ifs with cond
        · exact bad_bound_improved h even cond
        · exact bad_bound h
      have pos : 0<highBad q := by unfold highBad; split_ifs <;> norm_num
      exact apply_ratio h ha le_rfl big hf (gain_bound h badC pos) highCheck
  · have odd := Nat.not_even_iff_odd.mp even
    have ha : 5≤a := by omega
    have badC : (∏p∈PrimeCore.bad q S,cost p)≤1 := by simp [odd_no_bad h odd]
    exact apply_ratio h ha le_rfl big hf (gain_bound h badC (by norm_num)) oddCheck

end PrimeAtlas
