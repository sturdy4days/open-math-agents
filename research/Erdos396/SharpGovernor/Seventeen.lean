import SeventeenData
import OddBarrier
import BinaryFold
import LargePrime

namespace SharpGovernor

/-- The small-prime conditions used in the governor-window reduction. -/
def AllSmall (M k : ℕ) : Prop := ∀ p, p.Prime → p≤2*k → Progression p M (k+1)

theorem allSmall17 : AllSmall modulus17 17 := by
  intro p hp hs
  change p≤34 at hs
  by_cases ho : p=2
  · subst p
    intro n hn hd
    have hC : 2^5*(2^12-1) ∣ modulus17 := by decide +kernel
    have hf : v 2 (18:ℕ).factorial = 16 := factorial18 Nat.prime_two (by decide)
    apply binary_cofactor (e:=5) (m:=12) (by decide) hn (by decide) (by decide) (hC.trans hd)
    · change v 2 (18:ℕ).factorial ≤ 16; omega
    · intro j hj hjN
      have ht := score_le_closedMax Nat.prime_two (N:=18) (by decide) hj hjN
      have hmax : closedMax 2 18 = 9 := by
        rw [closedMax,show v 2 2=1 from Nat.prime_two.factorization_self]
        decide +kernel
      omega
  · have h := (local_barrier_iff_least (e:=exponent17 p) hp (N:=18) (by decide)).mpr (least18 hp hs).le
    intro n hn hd
    exact h n hn ((odd_exponent_divides hp hs ho).trans hd)

/-- The 22-digit modulus is the least for the simultaneous local conditions.
Every working positive modulus is a multiple of it. -/
theorem allSmall17_iff {M : ℕ} (hM : 0<M) : AllSmall M 17 ↔ modulus17 ∣ M := by
  constructor
  · intro h
    have replay {p : ℕ} (hp : p.Prime) (hs : p≤34) :
        Progression p (p^(v p M) * (ordCompl[p] M)) 18 := by
      rw [Nat.ordProj_mul_ordCompl_eq_self]
      exact h p hp hs
    have h2 := power_exceeds_on_progression Nat.prime_two (Nat.ordCompl_pos 2 hM.ne')
      (Nat.coprime_ordCompl Nat.prime_two hM.ne') (replay Nat.prime_two (by decide))
    have h5 : 5≤v 2 M := by
      by_contra! lt
      have := Nat.pow_le_pow_right (by decide : 0<2) (show v 2 M≤4 by omega)
      omega
    have two : 2^5 ∣ M := (Nat.prime_two.pow_dvd_iff_le_factorization hM.ne').mpr h5
    have odd {p : ℕ} (hp : p.Prime) (ho : p≠2) (hs : p≤34) : p^(exponent17 p) ∣ M := by
      have bound := (odd_progression_iff_least hp ho (Nat.ordCompl_pos p hM.ne') (Nat.coprime_ordCompl hp hM.ne')
        (N:=18) (by decide)).mp (replay hp hs)
      rw [least18 hp hs] at bound
      exact (hp.pow_dvd_iff_le_factorization hM.ne').mpr bound
    have f3 : 6561 ∣ M := odd (p:=3) (by decide) (by decide) (by decide)
    have d3 : 209952 ∣ M := (show Nat.Coprime 32 6561 by decide +kernel).mul_dvd_of_dvd_of_dvd two f3
    have f5 : 125 ∣ M := odd (p:=5) (by decide) (by decide) (by decide)
    have d5 : 26244000 ∣ M := (show Nat.Coprime 209952 125 by decide +kernel).mul_dvd_of_dvd_of_dvd d3 f5
    have f7 : 49 ∣ M := odd (p:=7) (by decide) (by decide) (by decide)
    have d7 : 1285956000 ∣ M := (show Nat.Coprime 26244000 49 by decide +kernel).mul_dvd_of_dvd_of_dvd d5 f7
    have f11 : 121 ∣ M := odd (p:=11) (by decide) (by decide) (by decide)
    have d11 : 155600676000 ∣ M := (show Nat.Coprime 1285956000 121 by decide +kernel).mul_dvd_of_dvd_of_dvd d7 f11
    have f13 : 169 ∣ M := odd (p:=13) (by decide) (by decide) (by decide)
    have d13 : 26296514244000 ∣ M := (show Nat.Coprime 155600676000 169 by decide +kernel).mul_dvd_of_dvd_of_dvd d11 f13
    have f17 : 289 ∣ M := odd (p:=17) (by decide) (by decide) (by decide)
    have d17 : 7599692616516000 ∣ M := (show Nat.Coprime 26296514244000 289 by decide +kernel).mul_dvd_of_dvd_of_dvd d13 f17
    have f19 : 19 ∣ M := odd (p:=19) (by decide) (by decide) (by decide)
    have d19 : 144394159713804000 ∣ M := (show Nat.Coprime 7599692616516000 19 by decide +kernel).mul_dvd_of_dvd_of_dvd d17 f19
    have f23 : 23 ∣ M := odd (p:=23) (by decide) (by decide) (by decide)
    have d23 : 3321065673417492000 ∣ M := (show Nat.Coprime 144394159713804000 23 by decide +kernel).mul_dvd_of_dvd_of_dvd d19 f23
    have f29 : 29 ∣ M := odd (p:=29) (by decide) (by decide) (by decide)
    have d29 : 96310904529107268000 ∣ M := (show Nat.Coprime 3321065673417492000 29 by decide +kernel).mul_dvd_of_dvd_of_dvd d23 f29
    have f31 : 31 ∣ M := odd (p:=31) (by decide) (by decide) (by decide)
    have d31 : 2985638040402325308000 ∣ M := (show Nat.Coprime 96310904529107268000 31 by decide +kernel).mul_dvd_of_dvd_of_dvd d29 f31
    exact d31
  · intro h p hp hs n hn hd
    exact allSmall17 p hp hs n hn (h.trans hd)

/-- Anderson's all-prime assembly with a parameterized small-prime hypothesis. -/
theorem governor_of_allSmall {M k n : ℕ} (hs : AllSmall M k) (hn : k<n) (hd : M ∣ n+1) :
    n.descFactorial (k+1) ∣ n.centralBinom ↔ ∀ i≤k, n-i ∣ (n-i).centralBinom := by
  have hpos : n.descFactorial (k+1)≠0 := (Nat.descFactorial_pos.mpr (by omega)).ne'
  have primewise (p : ℕ) (hp : p.Prime) :
      v p (n.descFactorial (k+1)) ≤ c p n ↔ ∀ i≤k, v p (n-i) ≤ c p (n-i) := by
    by_cases hsm : p≤2*k
    · obtain ⟨hprod,hgov⟩ := hs p hp hsm n hn hd
      refine ⟨fun _ i hi => ?_, fun _ => hprod⟩
      simpa [show n+1-(i+1)=n-i by omega] using hgov (i+1) (by omega) (by omega)
    · exact Erdos396Window.large_target hn hp (by omega)
  constructor
  · intro h i hi
    apply (Nat.factorization_le_iff_dvd (by omega) (Nat.centralBinom_pos _).ne').mp
    intro p
    by_cases hp : p.Prime
    · exact (primewise p hp).mp ((Nat.factorization_le_iff_dvd hpos (Nat.centralBinom_pos _).ne').mpr h p) i hi
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
  · intro h
    apply (Nat.factorization_le_iff_dvd hpos (Nat.centralBinom_pos _).ne').mp
    intro p
    by_cases hp : p.Prime
    · exact (primewise p hp).mpr fun i hi =>
        (Nat.factorization_le_iff_dvd (by omega) (Nat.centralBinom_pos _).ne').mpr (h i hi) p
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

theorem governor17 {n : ℕ} (hn : 17<n) (hd : 2985638040402325308000 ∣ n+1) :
    n.descFactorial 18 ∣ n.centralBinom ↔ ∀ i≤17, n-i ∣ (n-i).centralBinom :=
  governor_of_allSmall allSmall17 hn hd

end SharpGovernor
