import FeeSupport
import GridSevenTotal
namespace UnitChain
open Finset SevenForce SquareCore

def wallet (s : ℕ) (x : ℕ×ℕ) : ℚ :=
  let p := SquareCore.gridValue 17 x-1
  if 5<p ∧ p≠17 ∧ p≠target s ∧ p%3=1 ∧ p.Prime then gain p*UnitChain.price s p else 1

theorem wallet_one (s : ℕ) (x : ℕ×ℕ) : 1≤wallet s x := by
  unfold wallet
  dsimp only
  split_ifs with h
  · exact weighted_one h.1
  · rfl

theorem wallet_coarse (s : ℕ) (x : ℕ × ℕ) :
    wallet s x ≤ 1+2*(1/2:ℚ)^x.1*(1/5:ℚ)^x.2 := by
  let q : ℕ := 17
  have hq : 5≤q := by decide
  have qp : 0 < q := by decide
  have qrat : (5:ℚ) ≤ q := by exact_mod_cast hq
  have vmax : 2*loss q x ≤ 2*(1/2:ℚ)^x.1*(1/5:ℚ)^x.2 := by
    dsimp [loss]
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    exact one_div_le_one_div_of_le (by norm_num) qrat
  refine le_trans ?_ (show 1 + 2*loss q x ≤ 1 + 2*(1/2:ℚ)^x.1*(1/5:ℚ)^x.2 by linarith)
  unfold wallet
  dsimp only
  split_ifs with h
  · let p := SquareCore.gridValue q x-1
    have big : (5:ℚ) < p := by exact_mod_cast h.1
    let t : ℚ := SquareCore.gridValue q x
    have gv : 0 < SquareCore.gridValue q x := by unfold SquareCore.gridValue; positivity
    have pc : (p:ℚ) = t-1 := by
      dsimp [p,t]
      rw [Nat.cast_sub (by omega : 1 ≤ SquareCore.gridValue q x)]
      norm_num
    rw [loss_value qp]
    change gain p * UnitChain.price s p ≤ 1 + 2*(2/t)
    calc
      gain p * UnitChain.price s p ≤ gain p * ((p:ℚ)/(p-1)) :=
        mul_le_mul_of_nonneg_left (UnitChain.price_le _ _) (by unfold gain; positivity)
      _ = ((p:ℚ)+1)/(p-1) := div_mul_div_cancel₀ (by linarith : (p:ℚ)≠0)
      _ ≤ _ := by
        rw [pc]
        have bt : 6 < t := by linarith
        apply (div_le_iff₀ (by linarith)).mpr
        field_simp [show t≠0 by linarith]
        nlinarith
  · exact le_add_of_nonneg_right (by unfold loss; positivity)

abbrev Pair := ℕ×ℕ
def value (r : Pair) : ℚ := (r.1:ℚ)/r.2
def loose (p : ℕ) : Pair := (p+1,p-1)
def priced (s p : ℕ) : Pair :=
  if UnitChain.amt s p*(p-1) ≤ 1000000 then ((p+1)*(1000000+UnitChain.amt s p),p*1000000) else loose p

def smallDivisors : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
def composite (p : ℕ) : Bool := smallDivisors.any (fun d=>1<d ∧ d<p ∧ p%d=0)

theorem composite_false {p : ℕ} (pr : p.Prime) : composite p=false := by
  unfold composite
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨d,_,hd⟩ := List.any_eq_true.mp h
  simp only [decide_eq_true_eq] at hd
  have dv : d∣p := Nat.dvd_of_mod_eq_zero hd.2.2
  exact ((Nat.dvd_prime pr).mp dv).elim (by omega) (by omega)

def cell (s i j : ℕ) : Pair :=
  let p := SquareCore.gridValue 17 (i,j)-1
  if 5<p ∧ p≠17 ∧ p≠target s ∧ p%3=1 then
    if p<1000 then (if p.Prime then priced s p else (1,1))
    else (if composite p then (1,1) else loose p)
  else (1,1)

private theorem loose_bounds {p s : ℕ} (big : 5<p) : 0<(loose p).2 ∧ 1≤value (loose p) ∧
    gain p*UnitChain.price s p ≤ value (loose p) := by
  have pos : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
  have den : (0:ℚ)<p-1 := by linarith
  have v : value (loose p)=((p:ℚ)+1)/(p-1) := by simp [value,loose,Nat.cast_sub (by omega : 1≤p)]
  rw [v]
  refine ⟨by dsimp [loose]; omega,(le_div_iff₀ den).mpr (by linarith),?_⟩
  calc
    _ ≤ gain p*((p:ℚ)/(p-1)) := mul_le_mul_of_nonneg_left (UnitChain.price_le s p) (by unfold gain; positivity)
    _ = _ := div_mul_div_cancel₀ (by linarith : (p:ℚ)≠0)

private theorem priced_bounds {p s : ℕ} (big : 5<p) : 0<(priced s p).2 ∧ 1≤value (priced s p) ∧
    gain p*UnitChain.price s p ≤ value (priced s p) := by
  unfold priced
  split
  · have hp : (0:ℚ)<p := by exact_mod_cast (show 0<p by omega)
    have v : value ((p+1)*(1000000+UnitChain.amt s p),p*1000000) = gain p*(1+(UnitChain.amt s p:ℚ)/1000000) := by
      simp [value,gain]; field_simp
    rw [v]
    refine ⟨by dsimp; omega, ?_, ?_⟩
    · apply one_le_mul_of_one_le_of_one_le
      · exact (le_div_iff₀ hp).mpr (by linarith)
      · exact le_add_of_nonneg_right (by positivity)
    · exact mul_le_mul_of_nonneg_left (min_le_right ..) (by unfold gain; positivity)
  · exact loose_bounds big

theorem cell_bound (s i j : ℕ) : 0<(cell s i j).2 ∧ wallet s (i,j) ≤ value (cell s i j) := by
  let p := SquareCore.gridValue 17 (i,j)-1
  by_cases ok : 5<p ∧ p≠17 ∧ p≠target s ∧ p%3=1
  · have big := ok.1
    have trueOk (pr : p.Prime) : 5<p ∧ p≠17 ∧ p≠target s ∧ p%3=1 ∧ p.Prime := ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2,pr⟩
    by_cases sm : p<1000
    · by_cases pr : p.Prime
      · simpa only [cell,wallet,←show p=SquareCore.gridValue 17 (i,j)-1 from rfl,
          if_pos ok,if_pos sm,if_pos pr,if_pos (trueOk pr)] using
          And.intro (priced_bounds (s:=s) big).1 (priced_bounds (s:=s) big).2.2
      · simp [cell,wallet,←show p=SquareCore.gridValue 17 (i,j)-1 from rfl,ok,sm,pr,value]
    · by_cases pr : p.Prime
      · simpa only [cell,wallet,←show p=SquareCore.gridValue 17 (i,j)-1 from rfl,
          if_pos ok,if_neg sm,if_pos (trueOk pr),composite_false pr,Bool.false_eq_true,if_false] using
          And.intro (loose_bounds (s:=s) big).1 (loose_bounds (s:=s) big).2.2
      · simp only [cell,wallet,←show p=SquareCore.gridValue 17 (i,j)-1 from rfl,if_pos ok,
          if_neg sm,pr,and_false,if_false]
        split
        · norm_num [value]
        · exact ⟨(loose_bounds (s:=s) big).1,(loose_bounds (s:=s) big).2.1⟩
  · have nok : ¬(5<p ∧ p≠17 ∧ p≠target s ∧ p%3=1 ∧ p.Prime) := fun h => ok ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
    simp [cell,wallet,←show p=SquareCore.gridValue 17 (i,j)-1 from rfl,ok,nok,value]

end UnitChain
