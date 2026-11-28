import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1

/-! Prime-square obstructions for odd binary exponents of unitary-perfect numbers. -/
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

namespace OddExponent

/-- A simple odd factor forced by the binary exponent cannot supply an odd square
belonging to any prime apart from the single repeated odd prime 3. -/
theorem exclude {n t q z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % 2 = 1)
    (hq : q.Prime) (hq3 : 3 < q) (hz : z.Prime) (hz3 : 3 < z)
    (hqt : q ∣ 2 ^ t + 1) (hzq : z ^ 2 ∣ q + 1) : ¬ t ∣ padicValNat 2 n := by
  intro ht
  have he : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have htwo : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have htwoP := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, htwo, hn.2.ne'⟩
  obtain ⟨k, hk⟩ := ht
  have hkm : k % 2 = 1 := by
    rw [hk, Nat.mul_mod] at ha
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · simp [h] at ha
    · exact h
  have hodd : Odd k := Nat.odd_iff.mpr hkm
  have hpow := Odd.nat_add_dvd_pow_add_pow (2 ^ t) 1 hodd
  rw [one_pow, ← pow_mul, ← hk, ← he] at hpow
  have hfactor (p : ℕ) (hp : p ∈ n.primeFactors) : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ hp
  have hqn : q ∣ n := by
    have hdiv : q ∣ 2 * n := (hqt.trans hpow).trans (by simpa [add_comm] using hfactor 2 htwoP)
    exact (hq.dvd_mul.mp hdiv).resolve_left (fun h => by
      have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h
      omega)
  have hqP := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩
  have hsimple : n.factorization q = 1 := by
    have hp := hq.factorization_pos_of_dvd hn.2.ne' hqn
    have hsmall : ¬ 2 ≤ n.factorization q := by
      intro h
      have := (hs q).mp ⟨hq, by omega, (hq.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩
      omega
    omega
  have hstep := hfactor q hqP
  rw [hsimple, pow_one, add_comm] at hstep
  have hco : (z ^ 2).Coprime 2 := ((hz.odd_iff.mpr (by omega)).pow).coprime_two_right
  have : z = 3 := (hs z).mp ⟨hz, by omega, hco.dvd_of_dvd_mul_left (hzq.trans hstep)⟩
  omega

#print axioms exclude
end OddExponent
