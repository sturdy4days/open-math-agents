import GridBasics
import Caps
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! A uniform bound for all nonbinary coordinates in the 2,q-smooth terminal grid. -/
namespace SquareCore
open Finset SevenForce

def gridValue (q : ℕ) (x : ℕ × ℕ) : ℕ := 2^(x.1+1) * q^x.2

def primeWallet (q : ℕ) (x : ℕ × ℕ) : ℚ :=
  let p := gridValue q x - 1
  if 5 < p ∧ p ≠ q ∧ p % 3 = 1 ∧ p.Prime then gain p * price p else 1

theorem primeWallet_one (q : ℕ) (x : ℕ × ℕ) : 1 ≤ primeWallet q x := by
  unfold primeWallet
  dsimp only
  split_ifs with h
  · have gt : 5 < gridValue q x - 1 := h.1
    have pos : (0:ℚ) < (gridValue q x - 1 : ℕ) := by exact_mod_cast (show 0 < gridValue q x-1 by omega)
    have wg : 1 ≤ gain (gridValue q x-1) := (le_div_iff₀ pos).mpr (by linarith)
    exact one_le_mul_of_one_le_of_one_le wg (price_one _ (by omega))
  · rfl

def loss (q : ℕ) (x : ℕ × ℕ) : ℚ := (1/2:ℚ)^x.1 * (1/(q:ℚ))^x.2

private theorem loss_sum {q : ℕ} (hq : 4 ≤ q) (s : Finset (ℕ × ℕ))
    (mixed : ∀ x ∈ s, 0 < x.2) : ∑ x ∈ s, loss q x ≤ 2/((q:ℚ)-1) := by
  classical
  let M := s.sup Prod.fst + 1
  let N := s.sup Prod.snd + 1
  have sub : s ⊆ range M ×ˢ (range N).erase 0 := by
    intro x hx
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=Prod.fst) hx)),
      mem_erase.mpr ⟨(mixed x hx).ne',mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=Prod.snd) hx))⟩⟩
  have qr : (4:ℚ) ≤ q := by exact_mod_cast hq
  have qp : 0 < (q:ℚ) := by linarith
  have q1 : 0 < (q:ℚ)-1 := by linarith
  have t : (1:ℚ)/q < 1 := (div_lt_one qp).mpr (by linarith)
  have geom (c : ℚ) (p0 : 0 ≤ c) (p1 : c<1) (k : ℕ) :
      ∑ i∈range k,c^i ≤ (1-c)⁻¹ := by
    rw [←one_div,le_div_iff₀ (by linarith : 0<1-c),geom_sum_mul_neg]
    linarith [pow_nonneg p0 k]
  have first : ∑ i∈range M,(1/2:ℚ)^i ≤ 2 := by
    exact (geom (1/2) (by norm_num) (by norm_num) M).trans (by norm_num)
  have allj := geom (1/(q:ℚ)) (by positivity) t N
  have z : 0 ∈ range N := mem_range.mpr (Nat.zero_lt_succ _)
  rw [←sum_erase_add _ _ z, pow_zero] at allj
  have scalar : (1-1/(q:ℚ))⁻¹ = 1+1/((q:ℚ)-1) := by
    rw [show 1-1/(q:ℚ) = ((q:ℚ)-1)/q by field_simp, inv_div]
    field_simp [ne_of_gt q1]
    ring
  rw [scalar] at allj
  have second : ∑ j∈(range N).erase 0,(1/(q:ℚ))^j ≤ 1/((q:ℚ)-1) := by linarith
  calc
    _ ≤ ∑ x ∈ range M ×ˢ (range N).erase 0, loss q x :=
      sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => by unfold loss; positivity)
    _ = (∑ i∈range M,(1/2:ℚ)^i)*(∑ j∈(range N).erase 0,(1/(q:ℚ))^j) := by
      rw [sum_product]
      simp only [loss, ←mul_sum,←sum_mul]
    _ ≤ 2 * (1/((q:ℚ)-1)) := mul_le_mul first second (sum_nonneg (fun _ _ => by positivity)) (by norm_num)
    _ = _ := by ring

private theorem one_sub_prod {α : Type*} (s : Finset α) (f : α → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) : 1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1-f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, 0 ≤ f j ∧ f j ≤ 1 := fun j hj => hf j (mem_insert_of_mem hj)
    obtain ⟨h0,h1⟩ := hf i (mem_insert_self i s)
    have nonneg : 0 ≤ ∑ j ∈ s, f j := sum_nonneg fun j hj => (hs j hj).1
    rw [sum_insert hi,prod_insert hi]
    exact (show 1-(f i+∑ j ∈ s,f j) ≤ (1-f i)*(1-∑ j ∈ s,f j) by
      nlinarith [mul_nonneg h0 nonneg]).trans (mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr h1))

theorem loss_value {q : ℕ} (hq : 0 < q) (x : ℕ × ℕ) : loss q x = 2/(gridValue q x:ℚ) := by
  simp [loss,gridValue,pow_succ]
  field_simp

theorem primeWallet_cap {q : ℕ} (hq : 0<q) (x : ℕ × ℕ) (big : 2 < gridValue q x) :
    primeWallet q x ≤ (1-loss q x)⁻¹ := by
  let t : ℚ := gridValue q x
  have gt : 2<t := by dsimp [t]; exact_mod_cast big
  have lt1 : (2:ℚ)/t < 1 := (div_lt_one (by linarith)).mpr gt
  rw [loss_value hq]
  change primeWallet q x ≤ (1-2/t)⁻¹
  have inv : (1-2/t)⁻¹ = t/(t-2) := by
    rw [show 1-2/t=(t-2)/t by field_simp [show t≠0 by linarith],inv_div]
  rw [inv]
  unfold primeWallet
  dsimp only
  split_ifs with h
  · let p := gridValue q x-1
    have pos : (0:ℚ) < p := by exact_mod_cast (show 0<p by have := h.1; omega)
    have pc : (p:ℚ) = t-1 := by
      dsimp [p,t]
      rw [Nat.cast_sub (by omega : 1 ≤ gridValue q x)]
      norm_num
    calc
      gain p * price p ≤ gain p*((p:ℚ)/(p-1)) :=
        mul_le_mul_of_nonneg_left (price_le _) (by unfold gain; positivity)
      _ = ((p:ℚ)+1)/(p-1) := div_mul_div_cancel₀ pos.ne'
      _ = t/(t-2) := by rw [pc]; ring_nf
  · exact (le_div_iff₀ (by linarith)).mpr (by linarith)

theorem mixed_grid_bound {q : ℕ} (hq : 4 ≤ q) (s : Finset (ℕ × ℕ))
    (mixed : ∀ x ∈ s, 0 < x.2) :
    ∏ x ∈ s, primeWallet q x ≤ 1/(1-2/((q:ℚ)-1)) := by
  have qr : (4:ℚ) ≤ q := by exact_mod_cast hq
  have tpos : 0 < 1-2/((q:ℚ)-1) := by
    have : (2:ℚ)/((q:ℚ)-1)<1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have grid_big (x) (hx : x ∈ s) : 2 < gridValue q x := by
    have powq : q ≤ q^x.2 := by simpa using Nat.pow_le_pow_right (by omega : 0<q) (mixed x hx)
    have pow2 : 0 < (2:ℕ)^(x.1+1) := by positivity
    dsimp [gridValue]
    have hmul := Nat.mul_le_mul_right (q^x.2) (show 1 ≤ 2^(x.1+1) by omega)
    simp only [one_mul] at hmul
    omega
  have unit (x) (hx : x ∈ s) : 0 ≤ loss q x ∧ loss q x ≤ 1 := by
    rw [loss_value (by omega : 0<q)]
    have gt : (2:ℚ) < gridValue q x := by exact_mod_cast grid_big x hx
    exact ⟨by positivity,(div_le_one (by linarith)).mpr gt.le⟩
  have lower := (sub_le_sub_left (loss_sum hq s mixed) 1).trans (one_sub_prod s (loss q) unit)
  calc
    _ ≤ ∏ x ∈ s, (1-loss q x)⁻¹ := prod_le_prod
      (fun x _ => zero_le_one.trans (primeWallet_one q x)) (fun x hx => primeWallet_cap (by omega) x (grid_big x hx))
    _ = (∏ x ∈ s,(1-loss q x))⁻¹ := prod_inv_distrib _
    _ ≤ _ := by rw [←one_div]; exact one_div_le_one_div_of_le tpos lower

theorem mixed_grid_401 {q : ℕ} (hq : 401 ≤ q) (s : Finset (ℕ × ℕ))
    (mixed : ∀ x ∈ s, 0 < x.2) : ∏ x ∈ s, primeWallet q x ≤ 400/398 := by
  have hr : (401:ℚ) ≤ q := by exact_mod_cast hq
  have cap : (2:ℚ)/((q:ℚ)-1) ≤ 2/400 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith
  exact (mixed_grid_bound (by omega) s mixed).trans
    ((one_div_le_one_div_of_le (by norm_num : 0 < 1-(2:ℚ)/400)
      (sub_le_sub_left cap 1)).trans (by norm_num))

end SquareCore
