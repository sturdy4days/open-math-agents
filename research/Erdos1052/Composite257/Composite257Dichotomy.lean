import Pair257Lower

/-! The only possible composite odd part below the 818056 bound for the binary exponent is 241². -/

namespace Exponent257

theorem small_composite {n : ℕ} (H : ChaseCase n) (he : n.factorization 257 % 32 = 0)
    (hc : ¬ (padicValNat 2 n / 8).Prime) :
    padicValNat 2 n = 464648 ∨ 818056 ≤ padicValNat 2 n := by
  by_cases ha : 818056 ≤ padicValNat 2 n
  · exact Or.inr ha
  left
  let m := padicValNat 2 n / 8
  have h0 := (actual_lower H he).1
  have hr := H.residue
  have hm : 1 < m := by dsimp [m]; omega
  have hsmall : m < 102257 := by dsimp [m]; omega
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  obtain ⟨k,hk⟩ := hpm
  have hpd : p ∣ m := ⟨k,hk⟩
  have hkd : k ∣ m := ⟨p,by rw [hk,Nat.mul_comm]⟩
  have pmin := (actual_lower H he).2.1 p hp hpd
  have hk1 : 1 < k := by
    by_contra! h
    interval_cases k
    · simp at hk
      omega
    · simp at hk
      apply hc
      change m.Prime
      rw [hk]
      exact hp
  have hkprime : k.Prime := by
    by_contra hcomp
    have hl := composite_lower hk1 hcomp
      (fun q hq hd => (actual_lower H he).2.1 q hq (hd.trans hkd))
    have big := Nat.mul_le_mul pmin hl
    omega
  have heq : p = k := by
    rcases lt_trichotomy p k with h | h | h
    · exact (ha (two_distinct_818056 H he hp hkprime h hpd hkd)).elim
    · exact h
    · exact (ha (two_distinct_818056 H he hkprime hp h hkd hpd)).elim
  subst k
  have ps := prime_shortlisted H he hp hpd
  unfold shortlisted at ps
  rcases ps with rfl | rfl | rfl | rfl | hi
  · dsimp [m] at hk
    omega
  · exact (Pair257.excludes85849 H (by change 85849 ∣ m; rw [hk])).elim
  · exact (Pair257.excludes96721 H (by change 96721 ∣ m; rw [hk])).elim
  · omega
  · have big := Nat.mul_le_mul hi hi
    omega

#print axioms small_composite
end Exponent257
