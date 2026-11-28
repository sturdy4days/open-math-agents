import Progression

namespace SharpGovernor

def modulus17 := 2985638040402325308000

def exponent17 (p : ℕ) : ℕ := match p with
  | 2 => 16 | 3 => 8 | 5 => 3 | 7 | 11 | 13 | 17 => 2
  | 19 | 23 | 29 | 31 => 1 | _ => 0

private def fac17 (p : ℕ) : ℕ := match p with
  | 2 => 16 | 3 => 8 | 5 => 3 | 7 => 2 | 11 | 13 | 17 => 1 | _ => 0

private theorem facCertificate : ∀ p : Fin 35, p.val.Prime →
    p.val^(fac17 p.val) ∣ (18:ℕ).factorial ∧ ¬p.val^(fac17 p.val+1) ∣ (18:ℕ).factorial := by decide +kernel

private theorem expCertificate : ∀ p : Fin 35, p.val.Prime →
    max (p.val.log 18 + 1) (max (fac17 p.val)
      (2*p.val.log 18 + (if p.val ≠ 2 ∧ p.val ≤ 2*(18/p.val^(p.val.log 18)) then 1 else 0))) = exponent17 p.val := by decide +kernel

theorem factorial18 {p : ℕ} (hp : p.Prime) (hs : p≤34) : v p (18:ℕ).factorial = fac17 p := by
  obtain ⟨hd,hn⟩ := facCertificate ⟨p,by omega⟩ hp
  have pos := Nat.factorial_ne_zero 18
  have hlow : fac17 p ≤ v p (18:ℕ).factorial := (hp.pow_dvd_iff_le_factorization pos).mp hd
  have hhigh : ¬fac17 p+1 ≤ v p (18:ℕ).factorial := mt (hp.pow_dvd_iff_le_factorization pos).mpr hn
  omega

theorem least18 {p : ℕ} (hp : p.Prime) (hs : p≤34) : leastExponent p 18 = exponent17 p := by
  have he := expCertificate ⟨p,by omega⟩ hp
  change max _ (max (fac17 p) (2*p.log 18+(if p≠2 ∧ p≤2*(18/p^(p.log 18)) then 1 else 0))) = exponent17 p at he
  unfold leastExponent closedMax
  rw [factorial18 hp hs,show ∀ a b c : ℕ, a+b+c-b=a+c by omega]
  exact he

theorem odd_exponent_divides {p : ℕ} (hp : p.Prime) (hs : p≤34) (ho : p≠2) :
    p^(exponent17 p) ∣ modulus17 := by
  have cert : ∀ p : Fin 35, p.val.Prime → p.val≠2 → p.val^(exponent17 p.val) ∣ modulus17 := by decide +kernel
  exact cert ⟨p,by omega⟩ hp ho

end SharpGovernor
