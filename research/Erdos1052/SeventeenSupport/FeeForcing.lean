import FeeProduct
import SeventeenFirstExponent

namespace UnitChain
open Finset SevenForce CoreTwoFive PrimeCore PrimeAtlas

private theorem box_checks (s : Fin 4) : UnitChain.gridCap s * weighted s 11 ≤ 1498/1000 := by
  fin_cases s
  · have eq : rows 0 13=127028969 := by decide +kernel
    change UnitChain.gridCap 0*weighted 0 11≤_
    unfold UnitChain.gridCap; rw [eq]; decide +kernel
  · have eq : rows 1 13=135963762 := by decide +kernel
    change UnitChain.gridCap 1*weighted 1 11≤_
    unfold UnitChain.gridCap; rw [eq]; decide +kernel
  · have eq : rows 2 13=133699328 := by decide +kernel
    change UnitChain.gridCap 2*weighted 2 11≤_
    unfold UnitChain.gridCap; rw [eq]; decide +kernel
  · have eq : rows 3 13=133810414 := by decide +kernel
    change UnitChain.gridCap 3*weighted 3 11≤_
    unfold UnitChain.gridCap; rw [eq]; decide +kernel

private theorem stage_impossible {a f s : ℕ} {S : Finset ℕ} (h : PrimeCore.Kernel a 17 f S)
    (hf : 2≤f) (hs : s<4) (st : Stage s S) : False := by
  have tf : (target s).Prime ∧ 5<target s ∧ target s≠17 := by
    interval_cases s <;> decide +kernel
  have upper := forest_upper h hs (fun _ mp => supported h st mp tf.1 tf.2.1 tf.2.2)
  let G := PrimeCore.good 17 S
  let T := G.image (PrimeCore.code 17)
  have inj : Set.InjOn (PrimeCore.code 17) (G:Set ℕ) := by
    intro p mp r mr eq
    have d := congrArg (SquareCore.gridValue 17) eq
    rw [PrimeCore.good_decode h mp,PrimeCore.good_decode h mr] at d
    omega
  have gEq : (∏p∈G,weighted s p) = ∏x∈T,wallet s x := by
    rw [prod_image inj]
    apply prod_congr rfl
    intro p mp
    have m := PrimeCore.good_sub _ _ mp
    obtain ⟨pr,big,ne⟩ := h.ordinary _ m
    have nt : p≠target s := fun e => st.miss (e ▸ m)
    have res : p%3=1 := (mem_filter.mp mp).2
    simp [wallet,PrimeCore.good_decode h mp,weighted,big,ne,nt,res,pr]
  have glim := UnitChain.all_cells (q:=s) T
  rw [←gEq] at glim
  have sub := bad_subset_single h st.eleven (by decide)
  have b := prod_le_prod_of_subset_of_one_le sub (f:=weighted s)
    (fun p m => zero_le_one.trans (weighted_one (h.ordinary _ (PrimeCore.bad_sub _ _ m)).2.1))
    (fun p m _ => by obtain rfl := mem_singleton.mp m; exact weighted_one (by decide))
  rw [prod_singleton] at b
  have spl := prod_sdiff (show G⊆PrimeCore.terminals 17 S from filter_subset ..) (f:=weighted s)
  change (∏p∈PrimeCore.bad 17 S,weighted s p)*(∏p∈G,weighted s p)=_ at spl
  rw [←spl,mul_comm] at upper
  have pos : 0≤∏p∈G,weighted s p := prod_nonneg (fun p mp =>
    zero_le_one.trans (weighted_one (h.ordinary _ (PrimeCore.good_sub _ _ mp)).2.1))
  have wp : 0<weighted s 11 := zero_lt_one.trans_le (weighted_one (by decide))
  have g := (upper.trans_lt ((mul_le_mul_of_nonneg_left b pos).trans_lt
    (mul_lt_mul_of_pos_right glim wp))).trans_le (box_checks ⟨s,hs⟩)
  have ex := seventeen_exponents h hf
  have cp : factor 2 a * factor 17 f ≤ factor 2 12 * factor 17 4 := by
    apply mul_le_mul (factor_mono (by decide) ex.1) (factor_mono (by decide) ex.2.2.1)
    · unfold factor; positivity
    · unfold factor; positivity
  have pg : 0≤∏p∈S,gain p := prod_nonneg (fun p _ => by unfold gain; positivity)
  have total := (mul_le_mul_of_nonneg_right cp pg).trans_lt
    (mul_lt_mul_of_pos_left g (by norm_num [factor] : 0<factor 2 12*factor 17 4))
  rw [PrimeCore.ratio_balance h] at total
  norm_num [factor] at total

theorem four_additional_primes {a f : ℕ} {S : Finset ℕ} (h : PrimeCore.Kernel a 17 f S) (hf : 2≤f) :
    13∈S ∧ 43∈S ∧ 61∈S ∧ 67∈S := by
  have e := seventeen_eleven h hf
  have m13 : 13∈S := by
    by_contra no
    exact stage_impossible h hf (by decide : 0<4) ⟨e,no,by omega,by omega,by omega⟩
  have m43 : 43∈S := by
    by_contra no
    exact stage_impossible h hf (by decide : 1<4) ⟨e,no,fun _=>m13,by omega,by omega⟩
  have m61 : 61∈S := by
    by_contra no
    exact stage_impossible h hf (by decide : 2<4) ⟨e,no,fun _=>m13,fun _=>m43,by omega⟩
  have m67 : 67∈S := by
    by_contra no
    exact stage_impossible h hf (by decide : 3<4) ⟨e,no,fun _=>m13,fun _=>m43,fun _=>m61⟩
  exact ⟨m13,m43,m61,m67⟩

end UnitChain
