import Mathlib

/-! # The residual identity in the 3^11 branch of the unitary-perfect equation -/
namespace ElevenForest
open Finset
open scoped BigOperators Classical

def forced : Finset ℕ := {7,17,67,83,331,661}

theorem forced_ratio :
    (1+3^11)*(∏ p ∈ forced, (p+1)) = 2^13*3^3*(∏ p ∈ forced, p) := by decide

theorem residual_equation {a : ℕ} {P : Finset ℕ} (sub : forced ⊆ P)
    (eqn : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p)) :
    2^12*(2^a+1)*(∏ p ∈ P \ forced, (p+1)) =
    2^a*3^8*(∏ p ∈ P \ forced, p) := by
  have pl : (∏ p ∈ P \ forced, (p+1))*(∏ p ∈ forced, (p+1)) = ∏ p ∈ P, (p+1) := prod_sdiff sub
  have pr : (∏ p ∈ P \ forced, p)*(∏ p ∈ forced, p) = ∏ p ∈ P, p := prod_sdiff sub
  have f₁ : (∏ p ∈ forced, (p+1)) = 180778493952 := by decide
  have f₂ : (∏ p ∈ forced, p) = 144786913369 := by decide
  rw [←pl,←pr,f₁,f₂,pow_succ 2 a] at eqn
  norm_num at eqn ⊢
  nlinarith only [eqn]

theorem residual_abundancy {a : ℕ} {Q : Finset ℕ} (pr : ∀ p ∈ Q, 0 < p)
    (eqn : 2^12*(2^a+1)*(∏ p ∈ Q, (p+1)) = 2^a*3^8*(∏ p ∈ Q, p)) :
    (∏ p ∈ Q, ((p+1:ℚ)/p)) = (3^8:ℚ)*2^a/(2^12*(2^a+1)) := by
  have pos : (0:ℚ) < ∏ p ∈ Q, (p:ℚ) := prod_pos (fun p hp => by exact_mod_cast pr p hp)
  have power : (0:ℚ) < 2^a := by positivity
  have h : (2:ℚ)^12*(2^a+1)*(∏ p ∈ Q, (p+1:ℚ)) =
      2^a*3^8*(∏ p ∈ Q, (p:ℚ)) := by
    have hc := congrArg (fun t : ℕ => (t:ℚ)) eqn
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_prod,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using hc
  rw [prod_div_distrib,div_eq_div_iff (ne_of_gt pos) (by positivity)]
  linear_combination h

end ElevenForest
