import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Positivity

/-!
# Large-prime governor equivalence

Extracted from Connor Anderson, `Window.lean`, commit
`3efd28ebca82fd66406b3d15890ce594fc29b63c`, sections `large_stable` and
`large_target` with their helpers. `large_target` is exported here for reuse.
The large-prime shift argument is due to Carl Pomerance, Theorem 4.
-/

namespace Erdos396Window
open Nat

abbrev v (p a : ℕ) := a.factorization p

private theorem val_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (p : ℕ) :
    v p (x*y) = v p x+v p y := by
  simp [v,Nat.factorization_mul hx hy]

private theorem val_le_of_dvd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a∣b) (p : ℕ) :
    v p a ≤ v p b := (Nat.factorization_le_iff_dvd ha hb).mpr h p

private theorem val_step (m p : ℕ) :
    v p (m+1) + v p (centralBinom (m+1)) =
      v p (2*(2*m+1)) + v p (centralBinom m) := by
  have eq := congrArg (v p) (Nat.succ_mul_centralBinom_succ m)
  simpa only [val_mul (Nat.succ_ne_zero m) (Nat.centralBinom_pos _).ne',
    val_mul (show 2*(2*m+1)≠0 by positivity) (Nat.centralBinom_pos _).ne'] using eq

/-- Prime divisors above twice the window length have unchanged central-binomial
valuation when one moves from their unique block multiple to the endpoint. -/
theorem large_stable {p k t : ℕ} (hp : p.Prime) (hk : 2*k < p) (ht : p∣t) (i : ℕ)
    (hi : i≤k) : v p (centralBinom (t+i)) = v p (centralBinom t) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hp₂ : ¬p ∣ 2 := by
      intro h
      have := Nat.le_of_dvd (by decide : 0<2) h
      omega
    have hl₁ : ¬p ∣ (t+i)+1 := by
      intro h
      rw [Nat.add_assoc] at h
      have := Nat.le_of_dvd (by omega : 0<i+1) ((Nat.dvd_add_iff_right ht).mpr h)
      omega
    have hl₂ : ¬p ∣ 2*(2*(t+i)+1) := by
      intro h
      rcases hp.dvd_mul.mp h with h|h
      · exact hp₂ h
      · have h' : p ∣ 2*t+(2*i+1) := by convert h using 1; omega
        have := Nat.le_of_dvd (by omega : 0<2*i+1)
          ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right ht 2)).mpr h')
        omega
    have eq := val_step (t+i) p
    rw [show v p (t+i+1)=0 from Nat.factorization_eq_zero_of_not_dvd hl₁,
      show v p (2*(2*(t+i)+1))=0 from Nat.factorization_eq_zero_of_not_dvd hl₂,
      zero_add,zero_add] at eq
    exact eq.trans (ih (by omega))

private theorem unique_large {n k p i j : ℕ} (hk : k<n) (hp : k<p)
    (hi : i≤k) (hj : j≤k) (h₁ : p∣n-i) (h₂ : p∣n-j) : i=j := by
  have directed (a b : ℕ) (ha : a≤k) (hb : b≤k) (lt : a<b) (h₁ : p∣n-a) (h₂ : p∣n-b) : False := by
    have diff : p∣b-a := by
      convert Nat.dvd_sub h₁ h₂ using 1; omega
    have := Nat.le_of_dvd (by omega : 0<b-a) diff
    omega
  exact le_antisymm (le_of_not_gt (fun h => directed j i hj hi h h₂ h₁))
    (le_of_not_gt (fun h => directed i j hi hj h h₁ h₂))

private theorem val_window {n k : ℕ} (hn : k<n) (p : ℕ) :
    v p (n.descFactorial (k+1)) = ∑ i ∈ Finset.range (k+1), v p (n-i) := by
  simp only [v,Nat.descFactorial_eq_prod_range]
  rw [Nat.factorization_prod (fun i hi => by
    have := Finset.mem_range.mp hi
    omega)]
  simp

theorem large_target {n k p : ℕ} (hn : k<n) (hp : p.Prime) (hbig : 2*k < p) :
    v p (n.descFactorial (k+1)) ≤ v p (centralBinom n) ↔
      ∀ i≤k, v p (n-i) ≤ v p (centralBinom (n-i)) := by
  by_cases h : ∃ i≤k, p∣n-i
  · obtain ⟨i,hi,hpdiv⟩ := h
    have hother (j : ℕ) (hj : j≤k) (hne : j≠i) : v p (n-j)=0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hjd => hne (unique_large hn (by omega) hj hi hjd hpdiv))
    have eqw : v p (n.descFactorial (k+1)) = v p (n-i) := by
      rw [val_window hn,Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
      intro j hj hne
      exact hother j (by have := Finset.mem_range.mp hj; omega) hne
    have hstable := large_stable hp hbig hpdiv i hi
    rw [Nat.sub_add_cancel (by omega)] at hstable
    rw [eqw,hstable]
    exact ⟨fun h j hj => by by_cases eq : j=i; · simpa [eq] using h
                            · rw [hother j hj eq]; exact Nat.zero_le _, fun h => h i hi⟩
  · have hzero (j : ℕ) (hj : j≤k) : v p (n-j)=0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hdiv => h ⟨j,hj,hdiv⟩)
    rw [val_window hn,Finset.sum_eq_zero (fun j hj => hzero j (by have := Finset.mem_range.mp hj; omega))]
    exact ⟨fun _ j hj => by rw [hzero j hj]; exact Nat.zero_le _,fun _ => Nat.zero_le _⟩

end Erdos396Window
