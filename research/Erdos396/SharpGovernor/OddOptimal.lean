import ClosedMax
import Mathlib.FieldTheory.Finite.Basic

/-! High separated digits lift the valuation barrier to every coprime cofactor. -/

namespace SharpGovernor

/-- An isolated leading digit equal to one creates no carries when doubling in an odd base. -/
theorem central_add_isolated {p s x : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hx : 2*x < p^s) : c p (x+p^s) = c p x := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have bound : 2*(x+p^s) < p^(s+1) := by
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_left (p^s) hp3]
  have bound' : 2*x < p^(s+1) := by omega
  have carries (t : ℕ) (ht : 2*t < p^(s+1)) :
      c p t = ((Finset.Ico 1 (s+1)).filter (fun i => p^i ≤ t % p^i + t % p^i)).card := by
    simp only [c, v, Nat.centralBinom_eq_two_mul_choose, Nat.factorization_choose hp
      (show t ≤ 2*t by omega) (Nat.log_lt_of_lt_pow' (by omega) ht), show 2*t-t=t by omega]
  rw [carries _ bound, carries _ bound']
  congr 1
  apply Finset.filter_congr
  intro i hi
  have hid : p^i ∣ p^s := pow_dvd_pow p (by have := (Finset.mem_Ico.mp hi).2; omega)
  simp [Nat.add_mod x (p^s), Nat.mod_eq_zero_of_dvd hid]

/-- Base-z string of k+1 ones. -/
private def ones (z : ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 => ones z t + z^(t+1)

private theorem ones_pos (z t : ℕ) : 0 < ones z t := by
  induction t with
  | zero => simp [ones]
  | succ t ih => simp only [ones]; omega

private theorem ones_mod {z Q : ℕ} (hz : z ≡ 1 [MOD Q]) (t : ℕ) :
    ones z t ≡ t+1 [MOD Q] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hh : z^(t+1) ≡ 1 [MOD Q] := by simpa using hz.pow (t+1)
    exact ih.add hh

private theorem ones_room {z P : ℕ} (hz : 3 ≤ z) (hP : 0 < P) (t : ℕ) :
    2*(P*ones z t) < P*z^(t+1) := by
  induction t with
  | zero =>
    simp only [ones, mul_one, zero_add, pow_one]
    nlinarith [Nat.mul_le_mul_left P hz]
  | succ t ih =>
    rw [ones, Nat.mul_add, pow_succ z (t+1), ← mul_assoc]
    nlinarith [Nat.mul_le_mul_left (P*z^(t+1)) hz]

private theorem ones_preserves {p e d j : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hd : 0 < d)
    (hj : j ≤ p^e) (t : ℕ) : c p (p^e * ones (p^d) t - j) = c p (p^e-j) := by
  let P := p^e
  let z := p^d
  have hz : 3 ≤ z := by
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    exact hp3.trans (by simpa [z] using Nat.pow_le_pow_right hp.pos (show 1 ≤ d by omega))
  have hP : 0 < P := pow_pos hp.pos _
  change c p (P * ones z t-j) = c p (P-j)
  induction t with
  | zero => simp [ones]
  | succ t ih =>
    have hleft : j ≤ P*ones z t := hj.trans (Nat.le_mul_of_pos_right P (ones_pos z t))
    have hpow : P*z^(t+1)=p^(e+d*(t+1)) := by simp [P,z,pow_add,pow_mul]
    have hsmall := ones_room hz hP t
    have hi : 2*(P*ones z t-j) < p^(e+d*(t+1)) := by rw [← hpow]; omega
    rw [ones, Nat.mul_add, show P*ones z t+P*z^(t+1)-j = (P*ones z t-j)+P*z^(t+1) by omega,
      hpow, central_add_isolated hp ho hi, ih]

theorem odd_cofactor_witness {p e Q N : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hc : p.Coprime Q) (hN : N < p^e) :
    ∃ n, N ≤ n ∧ p^e*Q ∣ n+1 ∧
      ∀ j, 1 ≤ j → j ≤ N → c p (n+1-j) = c p (p^e-j) := by
  cases Q with
  | zero =>
    have := hp.ne_one
    simp_all
  | succ t =>
    let d := (t+1).totient
    let z := p^d
    let P := p^e
    have hP : 0<P := pow_pos hp.pos _
    have hd : 0<d := Nat.totient_pos.mpr (by omega)
    have hz : z ≡ 1 [MOD t+1] := Nat.ModEq.pow_totient hc
    have hit : t+1 ∣ ones z t := Nat.modEq_zero_iff_dvd.mp
      ((ones_mod hz t).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
    have low := Nat.le_mul_of_pos_right P (ones_pos z t)
    have pos : 0<P*ones z t := Nat.mul_pos hP (ones_pos z t)
    have pred : P*ones z t-1+1 = P*ones z t := by omega
    refine ⟨P*ones z t-1, by change N<P at hN; omega, ?_, ?_⟩
    · rw [pred]
      exact Nat.mul_dvd_mul_left P hit
    · intro j _ hj
      rw [pred]
      exact ones_preserves hp ho hd (hj.trans hN.le) t

end SharpGovernor
