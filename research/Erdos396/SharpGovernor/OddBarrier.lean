import OddOptimal
import Progression

/-! For an odd prime, a coprime cofactor never reduces the required exponent. -/

namespace SharpGovernor

theorem odd_progression_iff_least {p e Q N : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hQ : 0<Q) (hc : p.Coprime Q) (hN : 0<N) :
    Progression p (p^e*Q) N ↔ leastExponent p N ≤ e := by
  rw [← local_barrier_iff_least hp hN]
  constructor
  · intro h
    have hP := power_exceeds_on_progression hp hQ hc h
    obtain ⟨n,hn,hd,copy⟩ := odd_cofactor_witness hp ho hc hP
    have hprimary : p^e ∣ n+1 := (dvd_mul_right (p^e) Q).trans hd
    obtain ⟨endpoint,window⟩ := h n hn hd
    apply (local_barrier_iff hp hN).mpr
    refine ⟨hP, ?_, ?_⟩
    · have he := copy 1 (by decide) hN
      rw [Nat.add_sub_cancel,mersenne_val hp (by omega)] at he
      rwa [window_val hp hn hP hprimary,he] at endpoint
    · intro j hj hjN
      have bound := window j hj hjN
      have same : v p (n+1-j)=v p j := by
        apply val_near hp (by omega) hj (hjN.trans_lt hP)
        rwa [Nat.sub_add_cancel (by omega : j≤n+1)]
      rw [same, copy j hj hjN] at bound
      have := reflection hp hj (hjN.trans_lt hP)
      omega
  · intro h n hn hd
    exact h n hn ((dvd_mul_right (p^e) Q).trans hd)

end SharpGovernor
