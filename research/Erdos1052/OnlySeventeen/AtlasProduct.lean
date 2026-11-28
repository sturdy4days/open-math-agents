import AtlasCells

namespace PrimeAtlas
open Finset SquareCore

def rounded (acc : ℕ) (u : Pair) : ℕ := (acc*u.1+u.2-1)/u.2

private theorem le_rounded (acc : ℕ) {u : Pair} (hu : 0<u.2) : (acc:ℚ)*value u ≤ rounded acc u := by
  have hm := Nat.mod_lt (acc*u.1+u.2-1) hu
  have hd := Nat.mod_add_div (acc*u.1+u.2-1) u.2
  have hl : acc*u.1 ≤ u.2*rounded acc u := by unfold rounded; omega
  rw [Nat.mul_comm u.2 (rounded acc u)] at hl
  unfold value
  rw [←mul_div_assoc,div_le_iff₀ (by exact_mod_cast hu)]
  exact_mod_cast hl

def row (q i acc : ℕ) : ℕ→ℕ
  | 0 => acc
  | j+1 => rounded (row q i acc j) (cell q i j)

def rows (q : ℕ) : ℕ→ℕ
  | 0 => 100000000
  | i+1 => row q i (rows q i) 7

private theorem row_major (q i acc j : ℕ) :
    (acc:ℚ)*(∏y∈range j,primeWallet q (i,y)) ≤ row q i acc j := by
  induction j with
  | zero => simp [row]
  | succ j ih =>
    rw [prod_range_succ,←mul_assoc,row]
    have c := cell_bound q i j
    exact (mul_le_mul ih c.2 (zero_le_one.trans (primeWallet_one q (i,j))) (by positivity)).trans
      (le_rounded _ c.1)

theorem rows_major (q I : ℕ) :
    (100000000:ℚ)*(∏x∈range I ×ˢ range 7,primeWallet q x) ≤ rows q I := by
  rw [prod_product]
  induction I with
  | zero => simp [rows]
  | succ i ih =>
    rw [prod_range_succ,←mul_assoc,rows]
    exact (mul_le_mul_of_nonneg_right ih (prod_nonneg (fun j _ =>
      zero_le_one.trans (primeWallet_one q (i,j))))).trans (row_major ..)

def gridCap (q : ℕ) : ℚ := (10000/9993)*((rows q 13+1:ℕ):ℚ)/100000000

theorem all_cells {q : ℕ} (hq : 5≤q) (s : Finset (ℕ×ℕ)) :
    (∏x∈s,primeWallet q x) < gridCap q := by
  have h := rows_major q 13
  have box : (∏x∈range 13 ×ˢ range 7,primeWallet q x)
      < ((rows q 13+1:ℕ):ℚ)/100000000 := by
    push_cast
    linarith
  apply (CoreTwoFive.quinary_grid_bound (primeWallet q) (primeWallet_one q)
    (wallet_coarse hq) _ box s).trans_le
  unfold gridCap
  rw [mul_div_assoc]

end PrimeAtlas
