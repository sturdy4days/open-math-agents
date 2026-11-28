import GridFiveRows
import GridFiveTail
namespace CoreTwoFive
open SevenForce Finset
private theorem goodWallet_upper (x : ℕ×ℕ) : goodWallet x ≤ 1+2*(1/2:ℚ)^x.1*(1/5:ℚ)^x.2 := by
  have gx : 0<gridFiveValue x := by dsimp [gridFiveValue]; positivity
  have hrec : 2*(1/2:ℚ)^x.1*(1/5:ℚ)^x.2=4/(gridFiveValue x:ℚ) := by
    simp [gridFiveValue,pow_succ]; field_simp; ring
  rw [hrec]
  unfold goodWallet
  dsimp only
  split_ifs with h
  · let p := gridFiveValue x-1
    have big : 5<p := h.1
    have hp : (5:ℚ)<p := by exact_mod_cast big
    have hgp : (0:ℚ) < gridFiveValue x := by exact_mod_cast gx
    have bound : gain p * price p ≤ (p+1:ℚ)/(p-1) := by
      calc _ ≤ ((p+1:ℚ)/p)*((p:ℚ)/(p-1)) := mul_le_mul_of_nonneg_left (price_le p) (by positivity)
           _ = _ := div_mul_div_cancel₀ (by linarith : (p:ℚ)≠0)
    apply bound.trans
    have pp : (p:ℚ)=gridFiveValue x-1 := by dsimp [p]; rw [Nat.cast_sub (by omega : 1≤gridFiveValue x)]; norm_num
    have den : 0<(p:ℚ)-1 := by linarith
    field_simp
    nlinarith
  · exact le_add_of_nonneg_right (by positivity)


theorem full_grid (s : Finset (ℕ×ℕ)) : ∏ x∈s,goodWallet x < 1515/1000 :=
  (quinary_grid_bound goodWallet goodWallet_one goodWallet_upper _ full_box s).trans (by norm_num)

def pureWallet (x : ℕ×ℕ) := if x.2=0 then goodWallet x else 1

theorem pure_grid (s : Finset (ℕ×ℕ)) (hp : ∀x∈s,x.2=0) :
    ∏ x∈s,goodWallet x < 1325/1000 := by
  have one (x) : 1≤pureWallet x := by
    unfold pureWallet; split_ifs <;> first | exact goodWallet_one x | rfl
  have upper (x) : pureWallet x ≤ 1+2*(1/2:ℚ)^x.1*(1/5:ℚ)^x.2 := by
    apply le_trans _ (goodWallet_upper x)
    unfold pureWallet; split_ifs <;> first | rfl | exact goodWallet_one x
  have box : (∏ x∈range 13 ×ˢ range 7,pureWallet x) < 13233/10000 := by
    rw [prod_product]
    simpa [pureWallet] using pure_box
  have lim := quinary_grid_bound pureWallet one upper _ box s
  have eq : (∏ x∈s,pureWallet x) = ∏ x∈s,goodWallet x :=
    prod_congr rfl (fun x hx => by simp [pureWallet,hp x hx])
  rw [eq] at lim
  exact lim.trans (by norm_num)

end CoreTwoFive
