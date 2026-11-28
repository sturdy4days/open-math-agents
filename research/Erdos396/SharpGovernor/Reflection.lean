import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Linarith

namespace SharpGovernor

abbrev v (p n : ℕ) := n.factorization p
abbrev c (p n : ℕ) := v p n.centralBinom

theorem val_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (p : ℕ) :
    v p (x*y) = v p x + v p y := by simp [v,Nat.factorization_mul hx hy]

theorem val_step (m p : ℕ) : v p (m+1) + c p (m+1) =
    v p 2 + v p (2*m+1) + c p m := by
  have eq := congrArg (v p) (Nat.succ_mul_centralBinom_succ m)
  simpa only [val_mul (Nat.succ_ne_zero m) (Nat.centralBinom_pos _).ne',
    val_mul (show 2*(2*m+1)≠0 by positivity) (Nat.centralBinom_pos _).ne',
    val_mul (by decide : 2≠0) (by omega : 2*m+1≠0)] using eq

private theorem factorial_balance (p n : ℕ) :
    c p n + v p n.factorial + v p n.factorial = v p (2*n).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
  rw [show 2*n-n=n by omega] at h
  have hc : (2*n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [show c p n = v p ((2*n).choose n) by rw [c,Nat.centralBinom_eq_two_mul_choose]]
  have hv := congrArg (v p) h
  simpa only [val_mul (mul_ne_zero hc n.factorial_ne_zero) n.factorial_ne_zero,
    val_mul hc n.factorial_ne_zero] using hv

theorem central_scale {p : ℕ} (hp : p.Prime) (n : ℕ) : c p (p*n) = c p n := by
  have ht := factorial_balance p n
  have hs := factorial_balance p (p*n)
  have hv (m : ℕ) : v p (p*m).factorial = v p m.factorial + m := Nat.factorization_factorial_mul hp
  rw [show 2*(p*n)=p*(2*n) by ac_rfl, hv,hv] at hs
  omega

theorem central_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : c p (p^e) = v p 2 := by
  induction e with
  | zero => rfl
  | succ e ih => simpa only [pow_succ',central_scale hp] using ih

/-- Opposite nonzero residues modulo a prime power have the same valuation. -/
theorem val_opposite {p e a b : ℕ} (hp : p.Prime) (ha : 0<a) (hb : 0<b)
    (hs : p^e ∣ a+b) (hnot : ¬p^e ∣ b) : v p a = v p b := by
  have hnota : ¬p^e ∣ a := fun hd => hnot ((Nat.dvd_add_iff_right hd).mpr hs)
  have low {x : ℕ} (hx : 0<x) (h : ¬p^e ∣ x) : v p x ≤ e := by
    exact le_of_lt (lt_of_not_ge (mt (hp.pow_dvd_iff_le_factorization hx.ne').mpr h))
  have divides {a b : ℕ} (ha : 0<a) (hb : 0<b) (h : ¬p^e ∣ a) (hs : p^e ∣ a+b) :
      v p a ≤ v p b := by
    apply (hp.pow_dvd_iff_le_factorization hb.ne').mp
    have hd := (hp.pow_dvd_iff_le_factorization ha.ne').mpr (le_refl (v p a))
    exact (Nat.dvd_add_iff_right hd).mpr ((pow_dvd_pow p (low ha h)).trans hs)
  exact le_antisymm (divides ha hb hnota hs) (divides hb ha hnot (Nat.add_comm a b ▸ hs))

theorem val_near {p e a j : ℕ} (hp : p.Prime) (ha : 0<a) (hj : 0<j) (hlt : j<p^e)
    (hs : p^e ∣ a+j) : v p a = v p j :=
  val_opposite hp ha hj hs (Nat.not_dvd_of_pos_of_lt hj hlt)

private theorem val_reflect_twice {p e j : ℕ} (hp : p.Prime) (hj : 0<j) (hlt : j<2*p^e) :
    v p (2*p^e-j) = v p j := by
  by_cases eq : j=p^e
  · rw [eq,show 2*p^e-p^e=p^e by omega]
  apply val_opposite hp (by omega) hj
  · rw [Nat.sub_add_cancel hlt.le]; exact dvd_mul_left _ _
  · rintro ⟨t,ht⟩
    have ht₁ : 1 ≤ t := by
      by_contra! hl
      have hz : t=0 := by omega
      simp [hz] at ht
      omega
    have ht₂ : t<2 := by
      by_contra! h
      have := Nat.mul_le_mul_left (p^e) h
      omega
    have : t=1 := by omega
    simp_all

/-- Reflection identity strictly inside a prime power, including the binary tie. -/
theorem reflection {p e j : ℕ} (hp : p.Prime) (hj : 0<j) (hlt : j<p^e) :
    c p (p^e-j) + c p j + v p j = e + v p 2 := by
  induction j with
  | zero => omega
  | succ i ih =>
    by_cases hi : i=0
    · subst i
      simp only [Nat.zero_add] at *
      let P := p^e
      have hP : 1 < P := hlt
      have h := val_step (P-1) p
      have hnear := val_reflect_twice (e:=e) hp (j:=1) (by decide) (by change 1 < 2*P; omega)
      rw [show P-1+1=P by omega, show 2*(P-1)+1=2*P-1 by omega] at h
      change v p (2*P-1)=v p 1 at hnear
      have hz : v p 1=0 := by simp [v]
      have hmers : v p P=e := Nat.factorization_pow_self hp
      have hbase : c p P = v p 2 := central_pow hp e
      have hone : c p 1 = v p 2 := rfl
      change c p (P-1) + c p 1 + v p 1 = e + v p 2
      omega
    · have hi' : 0<i := by omega
      have prev := ih hi' (by omega)
      let P := p^e
      have hjP : i+1<P := hlt
      have hleft := val_step (P-(i+1)) p
      have hright := val_step i p
      rw [show P-(i+1)+1=P-i by omega,
          show 2*(P-(i+1))+1=2*P-(2*i+1) by omega] at hleft
      have hodd := val_reflect_twice (e:=e) hp (j:=2*i+1) (by omega) (by change 2*i+1<2*P; omega)
      have hpos : 0<P-i := by omega
      have hneg := val_near (e:=e) hp hpos hi' (by omega) (show p^e ∣ P-i+i by rw [Nat.sub_add_cancel (by omega : i≤P)])
      change c p (P-i) + c p i + v p i = e + v p 2 at prev
      change v p (2*P-(2*i+1))=v p (2*i+1) at hodd
      change c p (P-(i+1)) + c p (i+1) + v p (i+1) = e + v p 2
      omega

end SharpGovernor
