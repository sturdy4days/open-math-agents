import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring

/-! Specialization-independent cancellation lemma from the previous forest certificate. -/
namespace UnitaryForest
open Finset
open scoped BigOperators Classical

theorem cancel_potential {S P : Finset ℕ} (sub : P ⊆ S) (child : ℕ → ℕ)
    (map : ∀ p ∈ P, child p ∈ S) (inj : Set.InjOn child (P : Set ℕ))
    (w f : ℕ → ℚ) (wpos : ∀ q ∈ S, 0 ≤ w q) (fpos : ∀ q ∈ S, 0 < f q)
    (base : ∀ q ∈ S, w q ≤ f q)
    (step : ∀ p ∈ P, w (child p) * f p ≤ f (child p)) :
    ∏ q ∈ S, w q ≤ ∏ q ∈ S \ P, f q := by
  classical
  let C := P.image child
  have csub : C ⊆ S := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact map a ha
  have idW : (∏ p ∈ P, w (child p))=∏ q ∈ C, w q := (prod_image inj).symm
  have idF : (∏ p ∈ P, f (child p))=∏ q ∈ C, f q := (prod_image inj).symm
  have bounds : (∏ q ∈ C, w q) * (∏ p ∈ P, f p) ≤ ∏ q ∈ C, f q := by
    rw [←idW,←idF,←prod_mul_distrib]
    apply prod_le_prod
    · intro p hp
      exact mul_nonneg (wpos _ (map p hp)) (fpos _ (sub hp)).le
    · exact step
  have extra : (∏ q ∈ S \ C, w q) ≤ ∏ q ∈ S \ C, f q :=
    prod_le_prod (fun q h => wpos _ (mem_sdiff.mp h).1) (fun q h => base _ (mem_sdiff.mp h).1)
  have t := mul_le_mul bounds extra (prod_nonneg (fun q h => wpos _ (mem_sdiff.mp h).1))
    (prod_nonneg (fun q h => (fpos _ (csub h)).le))
  have parts (v : ℕ → ℚ) {T : Finset ℕ} (h : T ⊆ S) :
      (∏ q ∈ T, v q) * (∏ q ∈ S \ T, v q) = ∏ q ∈ S, v q := by
    rw [mul_comm,prod_sdiff h]
  have tp : (∏ q ∈ S, w q)*(∏ p ∈ P, f p) ≤ ∏ q ∈ S, f q := by
    rw [←parts w csub,←parts f csub]
    calc
      _ = ((∏ q ∈ C, w q)*(∏ p ∈ P, f p))*(∏ q ∈ S \ C, w q) := by ring
      _ ≤ _ := t
  rw [←parts f sub,mul_comm (∏ q ∈ P, f q)] at tp
  exact le_of_mul_le_mul_right tp (prod_pos (fun q h => fpos _ (sub h)))

end UnitaryForest
