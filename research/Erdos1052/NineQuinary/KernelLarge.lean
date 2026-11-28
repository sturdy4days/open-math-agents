import KernelRatio
import KernelGood
import KernelBad

namespace CoreTwoFive
open Finset SevenForce

private theorem split_target {a f : ℕ} {S : Finset ℕ} (h : Kernel a f S)
    {g b : ℚ} (glim : (∏p∈good S,cost p) < g) (blim : (∏p∈bad S,cost p) ≤ b) (bp : 0<b) :
    (∏p∈S,gain p) < g*b := by
  apply (forest_bound h).trans_lt
  have ch := prod_sdiff (show good S ⊆ terminals S from filter_subset ..) (f:=cost)
  change (∏p∈bad S,cost p)*(∏p∈good S,cost p) = _ at ch
  rw [← ch, mul_comm]
  have pos : 0≤∏p∈good S,cost p := prod_nonneg (fun p m => zero_le_one.trans (cost_one (h.ordinary _ (good_sub _ m)).2))
  exact (mul_le_mul_of_nonneg_left blim pos).trans_lt (mul_lt_mul_of_pos_right glim bp)

private theorem apply_ratio {a f A F : ℕ} {S : Finset ℕ} (h : Kernel a f S) (a0 : A≤a) (f0 : F≤f)
    {g : ℚ} (glim : (∏p∈S,gain p)<g) (compare : factor 2 A*(10/9:ℚ)*factor 5 F*g ≤ 2) : False := by
  have den : 0<factor 2 A*(10/9:ℚ)*factor 5 F := by unfold factor; positivity
  have cs : factor 2 a*(10/9:ℚ)*factor 5 f ≤ factor 2 A*(10/9:ℚ)*factor 5 F := by
    have a1 := factor_mono (by decide : 1<2) a0
    have f1 := factor_mono (by decide : 1<5) f0
    apply mul_le_mul (mul_le_mul_of_nonneg_right a1 (by norm_num)) f1
    · unfold factor; positivity
    · unfold factor; positivity
  have nonneg : 0≤∏p∈S,gain p := prod_nonneg (fun p m => (gain_pos (h.ordinary _ m).2).le)
  have r := (mul_le_mul_of_nonneg_right cs nonneg).trans_lt (mul_lt_mul_of_pos_left glim den)
  rw [ratio_balance h] at r
  exact (not_lt_of_ge compare) r

theorem large_kernel_impossible {a f : ℕ} {S : Finset ℕ} (h : Kernel a f S) (hf : 2≤f) (ha : 9≤a) : False := by
  have bs := bad_product_double h (bad_sub S) (fun _ m => bad_residue h m)
  rcases eq_or_lt_of_le hf with eq|gt
  · subst f
    have lim := split_target h (good_bound_two h) bs (by norm_num)
    exact apply_ratio h ha (le_refl 2) lim (by norm_num [factor])
  · by_cases e : f=3
    · subst f
      have sp := ledger_three h
      have dp := odd_three_donor 5 3 (by decide) (by decide)
      have smaller := spend_mono (q:=3) (bad_sub S)
      have cap := bad_product_single h (bad_sub S) (fun _ m => bad_residue h m) (by omega)
      have lim := split_target h (good_bound h) cap (by norm_num)
      exact apply_ratio h ha (le_refl 3) lim (by norm_num [factor])
    · have lim := split_target h (good_bound h) bs (by norm_num)
      exact apply_ratio h ha (show 4≤f by omega) lim (by norm_num [factor])

end CoreTwoFive
