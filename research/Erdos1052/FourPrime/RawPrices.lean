import DonorEnvelope
import FixedProduct

/-! Integral numerator and denominator pairs for the finite price certificate. -/
namespace UnitaryCost

open FixedProduct

def candidate (p : ℕ) : Bool := decide (5 ≤ p ∧ p < 20000) && screenedWide p

def raw (p e k j : ℕ) : Fraction :=
  (((max p 1)^e+1)*20000^k*90^j, (max p 1)^e*20001^k*91^j)

def leftPrice (s : Scenario) (p : ℕ) := raw p (allowance s p) 1 0

def rightPrice (s : Scenario) (p : ℕ) : Fraction :=
  if allowedSimple s p then raw p 1 (simpleCost p) (slots s p) else (1,1)

theorem raw_pos (p e k j : ℕ) : 0 < (raw p e k j).2 := by unfold raw; dsimp; positivity

theorem rightPrice_pos (s : Scenario) (p : ℕ) : 0 < (rightPrice s p).2 := by
  unfold rightPrice
  split <;> first | exact raw_pos _ _ _ _ | decide

theorem raw_value {p : ℕ} (hp : 1 ≤ p) (e k j : ℕ) :
    value (raw p e k j) = (1+1/(p:ℚ)^e)/(base2^k*charge^j) := by
  have hp0 : 0 < (p:ℚ) := by exact_mod_cast (show 0<p by omega)
  simp only [raw, value, max_eq_left hp, Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,
    base2,charge,div_pow]
  field_simp

theorem donorBonus_eq_factor (s : Scenario) (p : ℕ) :
    donorBonus s p = factor (candidate p) (leftPrice s p) (rightPrice s p) := by
  by_cases hg : screenedWide p=true ∧ 5≤p ∧ p<20000
  · have hc : candidate p=true := by simp [candidate,hg.1,hg.2]
    simp only [donorBonus,if_pos hg,factor,hc,if_true,leftPrice,raw_value (show 1≤p by omega),pow_one,pow_zero,mul_one]
    by_cases hS : allowedSimple s p
    · simp [rightPrice, hS, raw_value (show 1≤p by omega)]
    · simp [rightPrice,hS,value]
  · have hc : candidate p=false := by
      apply Bool.eq_false_iff.mpr
      simp_all [candidate, and_comm, and_assoc]
    simp [donorBonus,hg,factor,hc]

abbrev block (s : Scenario) (j acc : ℕ) := run candidate (leftPrice s) (rightPrice s) (100*j) acc 100

theorem block_bound (s : Scenario) (j acc : ℕ) :
    (acc:ℚ)*(∏ i ∈ Finset.range 100, donorBonus s (100*j+i)) ≤ block s j acc := by
  simp only [donorBonus_eq_factor]
  exact le_run _ _ _ _ _ _ (fun p => raw_pos _ _ _ _) (rightPrice_pos _)

theorem join_blocks (s : Scenario) (w : ℕ → ℕ) (b : ℕ)
    (h : ∀ j < b, block s j (w j) ≤ w (j+1)) :
    (w 0:ℚ)*(∏ p ∈ Finset.range (100*b), donorBonus s p) ≤ w b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, Finset.prod_range_add, ←mul_assoc]
    have ihb := ih (fun j hj => h j (by omega))
    have rest : 0 ≤ ∏ i ∈ Finset.range 100, donorBonus s (100*b+i) :=
      Finset.prod_nonneg fun i _ => (show (0:ℚ)≤1 by decide).trans (donorBonus_ge_one _ _)
    exact ((mul_le_mul_of_nonneg_right ihb rest).trans (block_bound s b (w b))).trans (by exact_mod_cast h b (by omega))

end UnitaryCost
