import Mathlib

/-! # The residual identity in the 3^19 branch of the unitary-perfect equation -/
namespace UnitaryForest
open Finset
open scoped BigOperators Classical

def forced : Finset ℕ := {5,7,11,13,23,31,131,389,2851,101917}

theorem forced_ratio :
    (1+3^19)*(∏ p ∈ forced, (p+1)) = 2^23*3^5*(∏ p ∈ forced, p) := by decide

theorem residual_equation {a : ℕ} {P : Finset ℕ} (sub : forced ⊆ P)
    (eqn : (2^a+1)*(1+3^19)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^19*(∏ p ∈ P, p)) :
    2^22*(2^a+1)*(∏ p ∈ P \ forced, (p+1)) =
    2^a*3^14*(∏ p ∈ P \ forced, p) := by
  have pl : (∏ p ∈ P \ forced, (p+1))*(∏ p ∈ forced, (p+1)) = ∏ p ∈ P, (p+1) := prod_sdiff sub
  have pr : (∏ p ∈ P \ forced, p)*(∏ p ∈ forced, p) = ∏ p ∈ P, p := prod_sdiff sub
  have f₁ : (∏ p ∈ forced, (p+1)) = 92672459919914434560 := by decide
  have f₂ : (∏ p ∈ forced, p) = 52839458385951682445 := by decide
  rw [←pl,←pr,f₁,f₂,pow_succ 2 a] at eqn
  norm_num at eqn ⊢
  nlinarith only [eqn]

theorem residual_abundancy {a : ℕ} {Q : Finset ℕ} (pr : ∀ p ∈ Q, 0 < p)
    (eqn : 2^22*(2^a+1)*(∏ p ∈ Q, (p+1)) = 2^a*3^14*(∏ p ∈ Q, p)) :
    (∏ p ∈ Q, ((p+1:ℚ)/p)) = (3^14:ℚ)*2^a/(2^22*(2^a+1)) := by
  have pos : (0:ℚ) < ∏ p ∈ Q, (p:ℚ) := prod_pos (fun p hp => by exact_mod_cast pr p hp)
  have power : (0:ℚ) < 2^a := by positivity
  have h : (2:ℚ)^22*(2^a+1)*(∏ p ∈ Q, (p+1:ℚ)) =
      2^a*3^14*(∏ p ∈ Q, (p:ℚ)) := by
    have hc := congrArg (fun t : ℕ => (t:ℚ)) eqn
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_prod,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using hc
  rw [prod_div_distrib,div_eq_div_iff (ne_of_gt pos) (by positivity)]
  linear_combination h

end UnitaryForest
