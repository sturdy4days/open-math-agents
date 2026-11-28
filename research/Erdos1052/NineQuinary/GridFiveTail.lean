import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! # A finite product over a binary-quinary grid

Adapted from the rectangular-grid argument in Strantalis's PR #40833.
The numerical constants here apply to a larger box and a different weight.
-/
namespace CoreTwoFive
open Finset

set_option maxHeartbeats 1000000 in
theorem quinary_grid_bound (w : ℕ × ℕ → ℚ) (hw : ∀ x, 1≤w x)
    (hu : ∀ x, w x ≤ 1+2*(1/2:ℚ)^x.1*(1/5:ℚ)^x.2)
    (bound : ℚ) (box_certificate : (∏ x ∈ (range 13 ×ˢ range 7),w x) < bound)
    (s : Finset (ℕ × ℕ)) : (∏ x ∈ s,w x) < ((10000/9993)*bound) := by
  classical
  let box := range 13 ×ˢ range 7
  let tailWeight (x : (ℕ × ℕ)) : ℚ := 2*(1/2:ℚ)^x.1*(1/5:ℚ)^x.2

  have geom (c : ℚ) (pos : 0≤c) (small : c<1) (N : ℕ) :
      ∑ i∈range N,c^i ≤ (1-c)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by linarith : 0<1-c),geom_sum_mul_neg]
    have := pow_nonneg pos N
    linarith

  have grid_sum (s : Finset (ℕ × ℕ)) : ∑ x∈s,tailWeight x ≤ 5 := by
    let M := s.sup Prod.fst + 1
    let N := s.sup Prod.snd + 1
    have sub : s⊆range M ×ˢ range N := by
      intro x hx
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=Prod.fst) hx)),
        mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=Prod.snd) hx))⟩
    apply le_trans (sum_le_sum_of_subset_of_nonneg sub (by intro i _ _; dsimp [tailWeight]; positivity))
    rw [sum_product]
    simp only [tailWeight,←mul_sum,←sum_mul]
    have h1 := geom (1/2) (by norm_num) (by norm_num) M
    have h2 := geom (1/5) (by norm_num) (by norm_num) N
    norm_num at h1 h2
    calc
      _ ≤ 2*2*(5/4:ℚ) := by gcongr
      _ = _ := by norm_num

  have shift_first (s : Finset (ℕ × ℕ)) (high : ∀ x∈s,13≤x.1) :
      ∑ x∈s,tailWeight x ≤ 5/2^13 := by
    let f (x : (ℕ × ℕ)) : (ℕ × ℕ) := (x.1-13,x.2)
    have inj : Set.InjOn f s := by
      intro x hx y hy eq
      have a := congrArg Prod.fst eq
      have b := congrArg Prod.snd eq
      dsimp [f] at a b
      exact Prod.ext (by have := high x hx; have := high y hy; omega) b
    have h := grid_sum (s.image f)
    rw [sum_image inj] at h
    have same (x : (ℕ × ℕ)) (mem : x∈s) : tailWeight x = (1/2:ℚ)^13*tailWeight (f x) := by
      have eq : x.1=13+(x.1-13) := by have := high x mem; omega
      dsimp [tailWeight,f]; nth_rw 1 [eq]; rw [pow_add]; ring
    rw [sum_congr rfl same,←mul_sum]
    norm_num
    linarith

  have shift_second (s : Finset (ℕ × ℕ)) (high : ∀ x∈s,7≤x.2) :
      ∑ x∈s,tailWeight x ≤ 5/5^7 := by
    let f (x : (ℕ × ℕ)) : (ℕ × ℕ) := (x.1,x.2-7)
    have inj : Set.InjOn f s := by
      intro x hx y hy eq
      have a := congrArg Prod.fst eq
      have b := congrArg Prod.snd eq
      dsimp [f] at a b
      exact Prod.ext a (by have := high x hx; have := high y hy; omega)
    have h := grid_sum (s.image f)
    rw [sum_image inj] at h
    have same (x : (ℕ × ℕ)) (mem : x∈s) : tailWeight x = (1/5:ℚ)^7*tailWeight (f x) := by
      have eq : x.2=7+(x.2-7) := by have := high x mem; omega
      dsimp [tailWeight,f]; nth_rw 1 [eq]; rw [pow_add]; ring
    rw [sum_congr rfl same,←mul_sum]
    norm_num
    linarith

  have tail_sum (s : Finset (ℕ × ℕ)) (out : ∀ x∈s,x∉box) :
      ∑ x∈s,tailWeight x < 7/10000 := by
    let t := s.filter (fun x => 13≤x.1)
    have sub : t⊆s := filter_subset ..
    have first := shift_first t (fun x h => (mem_filter.mp h).2)
    have second := shift_second (s\t) (by
      intro x hx
      obtain ⟨ms,mt⟩ := mem_sdiff.mp hx
      have low : x.1<13 := by by_contra! no; exact mt (mem_filter.mpr ⟨ms,no⟩)
      have outside := out x ms
      simp [box,low] at outside
      exact outside)
    rw [←sum_sdiff sub]
    linarith

  have product_aux (s : Finset (ℕ × ℕ)) (f : (ℕ × ℕ)→ℚ) (pos : ∀ x,0≤f x) :
      (∏ x∈s,(1+f x)) * (1-∑ x∈s,f x) ≤ 1 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      rw [prod_insert hx,sum_insert hx]
      have ps : 0 ≤ ∏ y∈s,(1+f y) := prod_nonneg (fun y _ => by linarith [pos y])
      have ss : 0 ≤ ∑ y∈s,f y := sum_nonneg (fun y _ => pos y)
      have step : (1+f x)*(1-(f x+∑ y∈s,f y))≤1-∑ y∈s,f y := by
        nlinarith [mul_nonneg ss (pos x),sq_nonneg (f x)]
      calc
        _ = (∏ y∈s,(1+f y)) * ((1+f x)*(1-(f x+∑ y∈s,f y))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left step ps
        _ ≤ 1 := ih

  have grid_product_upper (cert : (∏ x∈box,w x) < bound)
      (s : Finset (ℕ × ℕ)) : ∏ x∈s,w x < (10000/9993)*bound := by
    let t := s ∩ box
    have st : t⊆s := inter_subset_left
    have tb : t⊆box := inter_subset_right
    have tail := tail_sum (s\t) (by intro x hx b; exact (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,b⟩))
    have pos (x : (ℕ × ℕ)) : 0≤tailWeight x := by unfold tailWeight; positivity
    have fpos (x : (ℕ × ℕ)) : 0 ≤ (w x : ℚ) := zero_le_one.trans (hw x)
    have boxprod : ∏ x∈t,(w x : ℚ) < bound := by
      have lim := cert
      apply lt_of_le_of_lt _ lim
      exact prod_le_prod_of_subset_of_one_le tb (fun x _ => fpos x)
        (fun x _ _ => hw x)
    have prelim := product_aux (s\t) tailWeight pos
    have pp : 0 ≤ ∏ x∈s\t,(1+tailWeight x) := prod_nonneg (fun y _ => by linarith [pos y])
    have rem : ∏ x∈s\t,(1+tailWeight x) ≤ 10000/9993 := by
      nlinarith [mul_nonneg pp (show 0≤7/10000-∑ x∈s\t,tailWeight x by linarith)]
    have tailprod : ∏ x∈s\t,w x ≤ 10000/9993 :=
      (prod_le_prod (fun x _ => fpos x) (fun x _ => hu x)).trans rem
    rw [←prod_sdiff st]
    calc
      _ ≤ (10000/9993)*(∏ x∈t,w x) := mul_le_mul_of_nonneg_right tailprod (prod_nonneg (fun x _ => fpos x))
      _ < _ := mul_lt_mul_of_pos_left boxprod (by norm_num)
  exact grid_product_upper box_certificate s

end CoreTwoFive
