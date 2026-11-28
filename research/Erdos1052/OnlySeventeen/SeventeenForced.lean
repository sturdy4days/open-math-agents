import SeventeenEleven

namespace PrimeAtlas
open Finset SquareCore SevenForce CoreTwoFive PrimeCore

private theorem required_cell {a f r : ℕ} {S : Finset ℕ} (h : PrimeCore.Kernel a 17 f S)
    (hf : 2≤f) (x : ℕ×ℕ) (value : SquareCore.gridValue 17 x=r+1)
    (costly : (104/100:ℚ)≤primeWallet 17 x) : r∈S := by
  by_contra missing
  let T := (PrimeCore.good 17 S).image (PrimeCore.code 17)
  have outside : x∉T := by
    intro m
    obtain ⟨p,mp,e⟩ := mem_image.mp m
    have ie := congrArg (SquareCore.gridValue 17) e
    rw [PrimeCore.good_decode h mp,value] at ie
    have eq : p=r := by omega
    exact missing (eq ▸ PrimeCore.good_sub _ _ mp)
  have budget := (all_cells (by decide : 5≤17) (insert x T)).trans coefficient_seventeen
  rw [prod_insert outside] at budget
  have pos : 0≤∏y∈T,primeWallet 17 y := prod_nonneg (fun y _ => zero_le_one.trans (primeWallet_one _ y))
  have discounted : (∏y∈T,primeWallet 17 y)<1365/1040 := by
    linarith [mul_le_mul_of_nonneg_right costly pos]
  have tg := PrimeCore.code_product h
  change (∏p∈PrimeCore.good 17 S,cost p) = ∏y∈T,primeWallet 17 y at tg
  rw [←tg] at discounted
  have fbound := PrimeCore.forest_bound h
  have spl := prod_sdiff (show PrimeCore.good 17 S⊆PrimeCore.terminals 17 S from filter_subset ..) (f:=cost)
  change (∏p∈PrimeCore.bad 17 S,cost p)*(∏p∈PrimeCore.good 17 S,cost p)=_ at spl
  rw [←spl,mul_comm] at fbound
  have bs := PrimeCore.bad_bound h
  have pg : 0≤∏p∈PrimeCore.good 17 S,cost p := by rw [tg]; exact pos
  have g := fbound.trans_lt ((mul_le_mul_of_nonneg_left bs pg).trans_lt
    (mul_lt_mul_of_pos_right discounted (by norm_num)))
  have exp := seventeen_exponents h hf
  exact PrimeCore.apply_ratio h exp.1 (le_refl 17) (by decide) hf g (by norm_num [factor])

theorem seventeen_forced {a f : ℕ} {S : Finset ℕ} (h : PrimeCore.Kernel a 17 f S) (hf : 2≤f) :
    7∈S ∧ 11∈S ∧ 31∈S := by
  refine ⟨required_cell h hf (2,0) (by decide +kernel) (by decide +kernel),seventeen_eleven h hf,
    required_cell h hf (4,0) (by decide +kernel) (by decide +kernel)⟩

end PrimeAtlas
