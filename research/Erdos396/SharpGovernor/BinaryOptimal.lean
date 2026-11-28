import BinaryFold
import Progression

/-! Exact effect of an arbitrary odd cofactor on the two-adic progression tests. -/

namespace SharpGovernor

private theorem discount_exists {Q : ℕ} (hQ : 0<Q) : ∃ b : ℕ, ∃ y, Q ∣ y+1 ∧ c 2 y = b :=
  ⟨c 2 (Q-1), Q-1, by rw [Nat.sub_add_cancel hQ], rfl⟩

/-- The least binary digit sum amongst numbers equal to minus one modulo Q. -/
noncomputable def binaryDiscount (Q : ℕ) : ℕ := by
  classical
  exact if hQ : 0<Q then Nat.find (discount_exists hQ) else 0

theorem binaryDiscount_attained {Q : ℕ} (hQ : 0<Q) :
    ∃ y, Q ∣ y+1 ∧ c 2 y = binaryDiscount Q := by
  classical
  unfold binaryDiscount
  rw [dif_pos hQ]
  exact Nat.find_spec (discount_exists hQ)

theorem binaryDiscount_le {Q y : ℕ} (hQ : 0<Q) (hy : Q ∣ y+1) : binaryDiscount Q ≤ c 2 y := by
  classical
  unfold binaryDiscount
  rw [dif_pos hQ]
  exact Nat.find_min' (discount_exists hQ) ⟨y,hy,rfl⟩

private theorem binary_word {e j : ℕ} (y : ℕ) (hj : 0<j) (hP : j≤2^e) :
    c 2 (2^e*(y+1)-j) = c 2 y + c 2 (2^e-j) := by
  rw [Nat.mul_succ, show 2^e*y+2^e-j = 2^e*y+(2^e-j) by omega]
  exact binary_append e y (2^e-j) (by have := Nat.two_pow_pos e; omega)

private theorem binary_window_copy {e n y j : ℕ}
    (eqn : n+1=2^e*(y+1)) (hj : 0<j) (hjP : j<2^e) :
    c 2 (n+1-j) = c 2 y + c 2 (2^e-j) ∧ v 2 (n+1-j)=v 2 j := by
  have hbig : 2^e ≤ n+1 := eqn ▸ (Nat.le_mul_of_pos_right _ (Nat.succ_pos y))
  refine ⟨eqn ▸ binary_word y hj hjP.le, ?_⟩
  apply val_near Nat.prime_two (by omega) hj hjP
  rw [Nat.sub_add_cancel (by omega : j≤n+1),eqn]
  exact dvd_mul_right _ _

theorem binary_progression_iff_components {e Q N : ℕ} (hQ : 0<Q) (hc : Nat.Coprime 2 Q)
    (hN : 0<N) : Progression 2 (2^e*Q) N ↔
      N<2^e ∧ v 2 N.factorial ≤ e+binaryDiscount Q ∧ closedMax 2 N ≤ e+1+binaryDiscount Q := by
  have htwo : v 2 2=1 := Nat.prime_two.factorization_self
  constructor
  · intro h
    have hP := power_exceeds_on_progression Nat.prime_two hQ hc h
    obtain ⟨y, hqy, hweight⟩ := binaryDiscount_attained hQ
    let n := 2^e*(y+1)-1
    have hlarge : 2^e ≤ 2^e*(y+1) := Nat.le_mul_of_pos_right _ (by omega)
    have heqn : n+1=2^e*(y+1) := by dsimp [n]; have := Nat.two_pow_pos e; omega
    have hd : 2^e*Q ∣ n+1 := heqn ▸ Nat.mul_dvd_mul_left _ hqy
    have hn : N≤n := by omega
    obtain ⟨endpt,terms⟩ := h n hn hd
    have hdp : 2^e ∣ n+1 := (dvd_mul_right _ Q).trans hd
    have header := (binary_window_copy heqn (j:=1) (by decide) (by omega)).1
    rw [Nat.add_sub_cancel,mersenne_val Nat.prime_two (by omega), hweight] at header
    rw [window_val Nat.prime_two hn hP hdp, header] at endpt
    refine ⟨hP, by omega, ?_⟩
    obtain ⟨j,hj,hjN,winner⟩ := closedMax_attained Nat.prime_two hN
    have test := terms j hj hjN
    obtain ⟨hcopy,hval⟩ := binary_window_copy heqn hj (hjN.trans_lt hP)
    rw [hcopy,hval,hweight] at test
    have ident := reflection Nat.prime_two hj (hjN.trans_lt hP)
    omega
  · rintro ⟨hP,hfac,hscore⟩ n hn hd
    obtain ⟨t,ht⟩ := hd
    let z := Q*t
    have eqz : n+1=2^e*z := by simpa [z,Nat.mul_assoc] using ht
    have hz : z ≠ 0 := by intro h0; simp [h0] at eqz
    let y := z-1
    have hy : y+1=z := by dsimp [y]; omega
    have hqy : Q ∣ y+1 := hy ▸ dvd_mul_right _ _
    have eqn : n+1=2^e*(y+1) := hy ▸ eqz
    have hweight := binaryDiscount_le hQ hqy
    have hdp : 2^e ∣ n+1 := eqz ▸ dvd_mul_right _ _
    constructor
    · have head := (binary_window_copy eqn (j:=1) (by decide) (by omega)).1
      rw [Nat.add_sub_cancel,mersenne_val Nat.prime_two (by omega)] at head
      rw [window_val Nat.prime_two hn hP hdp,head]
      omega
    · intro j hj hjN
      obtain ⟨hcopy,hval⟩ := binary_window_copy eqn hj (hjN.trans_lt hP)
      have ident := reflection Nat.prime_two hj (hjN.trans_lt hP)
      have maxle := score_le_closedMax Nat.prime_two hN hj hjN
      rw [hcopy,hval]
      omega

noncomputable def binaryLeastExponent (Q N : ℕ) : ℕ :=
  max (Nat.log 2 N+1) (max (v 2 N.factorial-binaryDiscount Q) (closedMax 2 N-(1+binaryDiscount Q)))

theorem binary_progression_iff_least {e Q N : ℕ} (hQ : 0<Q) (hc : Nat.Coprime 2 Q)
    (hN : 0<N) : Progression 2 (2^e*Q) N ↔ binaryLeastExponent Q N ≤ e := by
  rw [binary_progression_iff_components hQ hc hN,← Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hN.ne',
    binaryLeastExponent,max_le_iff,max_le_iff]
  omega

theorem binaryDiscount_mersenne {m : ℕ} (hm : 2≤m) : binaryDiscount (2^m-1) = m-1 := by
  have hr : 2 ≤ 2^(m-1) := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤m-1 by omega)
  have he : 2^m = 2^(m-1)*2 := by conv_lhs => rw [← Nat.sub_add_cancel (show 1≤m by omega),pow_succ]
  have hQ : 0 < 2^m-1 := by omega
  apply le_antisymm
  · have hy : 2^m-1 ∣ 2*(2^(m-1)-1)+1 := by
      rw [show 2*(2^(m-1)-1)+1=2^m-1 by omega]
    have lower := binaryDiscount_le hQ hy
    rwa [central_scale Nat.prime_two, mersenne_val Nat.prime_two (by omega)] at lower
  · obtain ⟨y,hd,hw⟩ := binaryDiscount_attained hQ
    exact hw ▸ mersenne_weight hm y hd

end SharpGovernor
