import PrimeCoreTerminals
import PrimeCoreRatio
import GridSevenTotal

namespace PrimeCore
open Finset SevenForce CoreTwoFive

private theorem product_bound {a q f : ℕ} {S : Finset ℕ} (h : Kernel a q f S) {g b : ℚ}
    (good_bound : (∏x∈(good q S).image (code q),SquareCore.primeWallet q x)<g)
    (bad_bound : (∏p∈bad q S,cost p)≤b) (bp : 0<b) : (∏p∈S,gain p)<g*b := by
  have gg := code_product h
  rw [←gg] at good_bound
  apply (forest_bound h).trans_lt
  have split := prod_sdiff (show good q S ⊆ terminals q S from filter_subset ..) (f:=cost)
  change (∏p∈bad q S,cost p)*(∏p∈good q S,cost p)=_ at split
  rw [←split,mul_comm]
  have pos : 0≤∏p∈good q S,cost p := prod_nonneg (fun p m =>
    zero_le_one.trans (cost_one (h.ordinary _ (good_sub _ _ m)).2.1))
  exact (mul_le_mul_of_nonneg_left bad_bound pos).trans_lt (mul_lt_mul_of_pos_right good_bound bp)

private theorem criterion {a q f Q : ℕ} {S : Finset ℕ} (h : Kernel a q f S) (hf : 2≤f)
    (qbig : 1<Q) (qlo : Q≤q) (exception : 17≠q) {g : ℚ}
    (grid : ∀s : Finset (ℕ×ℕ), (∏x∈s,SquareCore.primeWallet q x)<g)
    (high : factor 2 8*factor Q 2*(g*(1122/1000))≤3/2)
    (odd : factor 2 3*factor Q 2*(g*1)≤3/2) : False := by
  by_cases ha : 8≤a
  · exact apply_ratio h ha qlo qbig hf (product_bound h (grid _) (bad_bound h) (by norm_num)) high
  have lo := at_least_two h
  obtain ⟨ne2,ne6⟩ := excluded_two_six h
  have ne4 : a≠4 := by rintro rfl; exact excluded_four h exception
  have oa : Odd a := Nat.odd_iff.mpr (by omega)
  have none : (∏p∈bad q S,cost p)≤1 := by simp [odd_no_bad h oa]
  exact apply_ratio h (by omega : 3≤a) qlo qbig hf (product_bound h (grid _) none (by norm_num)) odd

theorem large_prime_empty {a q f : ℕ} {S : Finset ℕ} (hq : 401≤q) (hf : 2≤f) : ¬Kernel a q f S :=
  fun h => criterion h hf (by decide : 1<401) hq (by omega) (grid_large_prime hq)
    (by norm_num [factor]) (by norm_num [factor])

theorem seven_empty {a f : ℕ} {S : Finset ℕ} (hf : 2≤f) : ¬Kernel a 7 f S :=
  fun h => criterion h hf (by decide : 1<7) le_rfl (by decide) SquareCore.seven_full_grid
    (by norm_num [factor]) (by norm_num [factor])

end PrimeCore
