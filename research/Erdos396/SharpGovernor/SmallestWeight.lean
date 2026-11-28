import BinaryOptimal

namespace SharpGovernor

theorem binary_weight (n : ℕ) : c 2 n = (Nat.digits 2 n).sum := by
  have hv := Nat.sub_one_mul_factorization_factorial (n:=n) Nat.prime_two
  change 1 * (n.factorial.factorization 2) = n - _ at hv
  rw [one_mul] at hv
  have hb := binary_balance n
  change c 2 n + n.factorial.factorization 2 = n at hb
  have := Nat.digit_sum_le 2 n
  omega

/-- For odd Q the binary correction is one less than the standard smallest
weight of a positive multiple, `swm(Q)`. See Clokie et al. (2022). -/
theorem discount_eq_smallest_weight {Q : ℕ} (hQ : 0<Q) (hc : Nat.Coprime 2 Q) :
    (∀ w, 0<w → Q ∣ w → binaryDiscount Q+1 ≤ (Nat.digits 2 w).sum) ∧
    ∃ w, 0<w ∧ Q ∣ w ∧ (Nat.digits 2 w).sum = binaryDiscount Q+1 := by
  have lower (w : ℕ) (hw : 0<w) (hd : Q ∣ w) : binaryDiscount Q+1 ≤ c 2 w := by
    induction w using Nat.strong_induction_on with
    | h w ih =>
      rcases Nat.mod_two_eq_zero_or_one w with he | ho
      · let a := w/2
        have heq : w=2*a := by dsimp [a]; omega
        rw [heq,central_scale Nat.prime_two]
        rw [heq] at hd
        exact ih a (by dsimp [a]; omega) (by omega) (hc.symm.dvd_of_dvd_mul_left hd)
      · let a := w/2
        have heq : w=2*a+1 := by dsimp [a]; omega
        rw [heq] at hd ⊢
        have h := binaryDiscount_le hQ hd
        rw [central_scale Nat.prime_two] at h
        rw [binary_odd]
        omega
  refine ⟨fun w hw hd => by rw [← binary_weight]; exact lower w hw hd,?_⟩
  obtain ⟨y,hy,hv⟩ := binaryDiscount_attained hQ
  refine ⟨y+1,by omega,hy,?_⟩
  rw [← binary_weight]
  have hlow := lower (y+1) (by omega) hy
  have hup := binary_subadditive y 1
  have hone : c 2 1=1 := Nat.prime_two.factorization_self
  omega

end SharpGovernor
