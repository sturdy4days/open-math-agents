import Mathlib

/-! # A uniform bound on the large-prime tail of a simple factor forest

A parent p chooses one odd prime child q dividing p+1. Distinct parents have
distinct children and p≥2q−1. The same potential bounds chains crossing an
arbitrary threshold and chains starting above it.
-/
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

def weight (T q : ℕ) : ℚ := if T < q then (q+1:ℚ)/q else 1
def potential (T q : ℕ) : ℚ := 1 + 2 / max (T:ℚ) (q-1:ℚ)

theorem potential_step {T q p : ℕ} (ht : 0 < T) (hq : 2 ≤ q) (h : 2*q ≤ p+1) :
    weight T q * potential T p ≤ potential T q := by
  have qle : q ≤ p := by omega
  have qt : (0:ℚ)<q := by exact_mod_cast (by omega : 0<q)
  have pt : (0:ℚ)<T := by exact_mod_cast ht
  have qbig : (1:ℚ)<q := by exact_mod_cast (show 1<q by omega)
  have q1 : (0:ℚ)<q-1 := sub_pos.mpr qbig
  have qr : (q:ℚ) ≤ p := by exact_mod_cast qle
  by_cases small : q ≤ T
  · rw [weight,if_neg (by omega),one_mul,potential,potential]
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_left (by norm_num) (lt_of_lt_of_le pt (le_max_left _ _))
    exact max_le_max_left _ (sub_le_sub_right qr 1)
  · have gt : (T:ℚ) ≤ q-1 := by
      have h : T+1≤q := by omega
      have hh : (T:ℚ)+1 ≤ q := by exact_mod_cast h
      linarith
    have gp : (T:ℚ) ≤ p-1 := gt.trans (sub_le_sub_right qr 1)
    have po : (0:ℚ)<p-1 := lt_of_lt_of_le pt gp
    have key : (2:ℚ)*q ≤ p+1 := by exact_mod_cast h
    rw [weight,if_pos (by omega),potential,potential,max_eq_right gp,max_eq_right gt]
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr key) (show (0:ℚ) ≤ q+1 by positivity)]

theorem tail_product {T : ℕ} (ht : 0 < T) {S P : Finset ℕ}
    (low : ∀ q ∈ S, 2 ≤ q) (sub : P ⊆ S) (child : ℕ → ℕ)
    (map : ∀ p ∈ P, child p ∈ S) (inj : Set.InjOn child (P : Set ℕ))
    (size : ∀ p ∈ P, 2*child p ≤ p+1) :
    ∏ q ∈ S, weight T q ≤ ∏ q ∈ S \ P, potential T q := by
  have ht' : (0:ℚ)<T := by exact_mod_cast ht
  apply cancel_potential sub child map inj
  · intro q hq
    unfold weight
    split <;> positivity
  · intro q hq
    have pos : (0:ℚ) < max (T:ℚ) (q-1:ℚ) := lt_of_lt_of_le ht' (le_max_left _ _)
    unfold potential
    positivity
  · intro q hq
    have hq2 := low _ hq
    have qr : (1:ℚ)<q := by exact_mod_cast (show 1<q by omega)
    by_cases small : q ≤ T
    · have pos : (0:ℚ) < max (T:ℚ) (q-1:ℚ) := lt_of_lt_of_le ht' (le_max_left _ _)
      simp only [weight,if_neg (by omega : ¬T<q),potential]
      linarith [div_nonneg (by norm_num : (0:ℚ)≤2) pos.le]
    · have qt : (T:ℚ)+1 ≤ q := by exact_mod_cast (show T+1≤q by omega)
      have d : (T:ℚ)≤q-1 := by linarith
      have pos : (0:ℚ)<q-1 := sub_pos.mpr qr
      have qq : (0:ℚ)<q := by linarith
      rw [weight,if_pos (by omega),potential,max_eq_right d]
      field_simp
      nlinarith
  · intro p hp
    exact potential_step ht (low _ (map _ hp)) (size _ hp)

theorem mixed_chain_bound {q p : ℕ} (qlo : 2 ≤ q) (gap : 4*q ≤ p+1) :
    ((q+1:ℚ)/q)*((p+1:ℚ)/(p-1:ℚ)) ≤ (2*q+2:ℚ)/(2*q-1:ℚ) := by
  have qq : (0:ℚ)<q := by exact_mod_cast (show 0<q by omega)
  have q2 : (1:ℚ)<2*q := by exact_mod_cast (show 1<2*q by omega)
  have pp : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
  have g : (4:ℚ)*q ≤ p+1 := by exact_mod_cast gap
  have qd : (0:ℚ)<2*q-1 := sub_pos.mpr q2
  have pd : (0:ℚ)<p-1 := sub_pos.mpr pp
  rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos qq pd) qd]
  nlinarith [mul_nonneg (sub_nonneg.mpr g) (show (0:ℚ)≤q+1 by positivity)]

end UnitaryForest
