import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! The multiplicative identity is due to Subbarao and Warren. The public reduction by Adam Carter supplies its Lean proof. -/
namespace UnitaryCost

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)
theorem two_dvd_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : 2 ∣ n := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hprod := prod_eq_two_mul h
  by_contra h2
  have hev : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun e => h2 (e ▸ Nat.dvd_of_mem_primeFactors hp)
    have hpo : Odd p := hpp.odd_of_ne_two hp2
    have := (hpo.pow (n := n.factorization p)).add_one
    rw [add_comm]
    exact even_iff_two_dvd.mp this
  have h2k : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hev
  have hcard : n.primeFactors.card ≤ 1 := by
    by_contra hc
    have h4 : 2 ^ 2 ∣ 2 * n := (pow_dvd_pow 2 (by omega)).trans h2k
    norm_num at h4
    omega
  rcases Nat.lt_or_ge n.primeFactors.card 1 with hc | hc
  · have h0 : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    have hself := prod_primeFactors_pow_self hn0
    rw [h0, Finset.prod_empty] at hprod hself
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : n.primeFactors.card = 1)
    have hself := prod_primeFactors_pow_self hn0
    rw [hp, Finset.prod_singleton] at hprod hself
    have h1 : n = 1 := by omega
    rw [h1] at hp
    simp at hp

theorem two_mem {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : 2 ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, h.2.ne'⟩

theorem factor_pos {p n : ℕ} (hp : p ∈ n.primeFactors) : 0 < n.factorization p :=
  (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).2.2
    (Nat.dvd_of_mem_primeFactors hp)

theorem cost_identity {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∑ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p).factorization 2 = n.factorization 2 + 1 := by
  have fact := congrArg (fun m : ℕ => m.factorization 2) (prod_eq_two_mul h)
  change (∏ p ∈ n.primeFactors, (1+p^n.factorization p)).factorization 2 = (2*n).factorization 2 at fact
  rw [Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by norm_num) h.2.ne', Finsupp.add_apply] at fact
  rw [← Finset.add_sum_erase _ _ (two_mem h)] at fact
  have hzero : (1+2^n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have hdiv : 2 ∣ 2^n.factorization 2 := dvd_pow_self 2 (factor_pos (two_mem h)).ne'
    omega
  rw [hzero, zero_add, Nat.prime_two.factorization_self] at fact
  omega

theorem simple_residue {p n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n)
    (hp : p ∈ n.primeFactors) (he : n.factorization p=1) : p%3=1 := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have hp3 : p ≠ 3 := by rintro rfl; exact h3 (Nat.dvd_of_mem_primeFactors hp)
  have h0 : p%3 ≠ 0 := by
    intro h0
    exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
  have h1 : 1+p^n.factorization p ∣ 2*n := by
    rw [← prod_eq_two_mul h]
    exact Finset.dvd_prod_of_mem _ hp
  rw [he, pow_one] at h1
  by_contra hc
  have h3p : 3 ∣ 1+p := by omega
  exact h3 ((Nat.prime_three.dvd_mul.mp (h3p.trans h1)).resolve_left (by decide))

theorem large_odd_prime {p n : ℕ} (h3 : ¬3∣n) (hp : p ∈ n.primeFactors.erase 2) :
    5 ≤ p := by
  have hpf := Finset.mem_of_mem_erase hp
  have hne := Finset.ne_of_mem_erase hp
  have hpr := Nat.prime_of_mem_primeFactors hpf
  by_contra! hsmall
  interval_cases p <;> first | contradiction | exact h3 (Nat.dvd_of_mem_primeFactors hpf)

theorem weight_eq {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (1 + 1 / (2 : ℚ) ^ n.factorization 2) *
      ∏ q ∈ n.primeFactors.erase 2, (1 + 1 / (q : ℚ) ^ n.factorization q) = 2 := by
  have hn : n ≠ 0 := h.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩
  have hE : ((∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) : ℕ) : ℚ) = 2 * (n : ℚ) := by
    exact_mod_cast prod_eq_two_mul h
  have hN : ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℚ) = (n : ℚ) := by
    exact_mod_cast prod_primeFactors_pow_self hn
  push_cast at hE hN
  have hpos : ∀ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) ≠ 0 := fun p hp =>
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have key : ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ n.factorization p) = 2 := by
    calc ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ n.factorization p)
        = ∏ p ∈ n.primeFactors, ((1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p) :=
          Finset.prod_congr rfl fun p hp => by rw [add_div, div_self (hpos p hp), add_comm]
      _ = (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) /
            ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by rw [Finset.prod_div_distrib]
      _ = 2 := by rw [hE, hN, mul_div_assoc, div_self hn', mul_one]
  rwa [← Finset.mul_prod_erase _ _ h2pf] at key


end UnitaryCost
