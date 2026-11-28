import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! A necessary power-of-two divisibility condition for unitary perfect numbers coprime to three. -/


/- The multiplicative identity is due to Subbarao and Warren. The public reduction by Adam Carter supplies its Lean proof. -/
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


namespace UnitaryCost

def base : ℚ := 3001 / 3000

def simpleCost (p : ℕ) : ℕ :=
  if 128 ∣ p+1 then 7 else if 64 ∣ p+1 then 6 else if 32 ∣ p+1 then 5 else
  if 16 ∣ p+1 then 4 else if 8 ∣ p+1 then 3 else if 4 ∣ p+1 then 2 else 1

/-- Trial division provides a computable overestimate of the set of primes. -/
def trialDivisors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109]

def screened (p : ℕ) : Bool := trialDivisors.all fun q => p%q != 0 || p == q

theorem prime_screened {p : ℕ} (hp : p.Prime) : screened p = true := by
  apply List.all_eq_true.mpr
  intro q hq
  by_cases hr : p%q=0
  · have hq1 : ∀ z ∈ trialDivisors, z ≠ 1 := by decide
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hr) with h | h
    · exact False.elim (hq1 _ hq h)
    · simp [h]
  · simp [hr]

def bonus (p : ℕ) : ℚ :=
  if screened p = true ∧ 5 ≤ p ∧ p < 3000 then
    max 1 (max ((1+1/(p:ℚ)^2)/base)
      (if p%3=1 then (1+1/(p:ℚ))/base^(simpleCost p) else 1))
  else 1

theorem base_one : 1 ≤ base := by norm_num [base]

theorem simpleCost_le {p : ℕ} (hp : p.Prime) (h : p ≠ 2) :
    simpleCost p ≤ (1+p).factorization 2 := by
  have bound (k : ℕ) (hk : 2^k ∣ p+1) : k ≤ (1+p).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by simpa [Nat.add_comm] using hk)
  have h2 : 2 ∣ p+1 := even_iff_two_dvd.mp (hp.odd_of_ne_two h).add_one
  unfold simpleCost
  split <;> try exact bound _ (by assumption)
  split <;> try exact bound _ (by assumption)
  split <;> try exact bound _ (by assumption)
  split <;> try exact bound _ (by assumption)
  split <;> try exact bound _ (by assumption)
  split <;> exact bound _ (by assumption)

theorem bonus_ge_one (p : ℕ) : 1 ≤ bonus p := by
  unfold bonus
  split <;> simp

theorem cost_pos {p e : ℕ} (hp : p.Prime) (hp2 : p≠2) :
    1 ≤ (1+p^e).factorization 2 := by
  apply (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp
  rw [add_comm]
  exact even_iff_two_dvd.mp ((hp.odd_of_ne_two hp2).pow (n:=e)).add_one

theorem local_envelope {p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 0 < e)
    (hc : e = 1 → p%3=1) :
    1+1/(p:ℚ)^e ≤ bonus p * base^((1+p^e).factorization 2) := by
  have bp : 0 < base := by norm_num [base]
  have hp1 : (1:ℚ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hp0 : 0 < (p:ℚ) := by positivity
  have cost1 := cost_pos (e:=e) hp (by omega)
  have min1 : base ≤ base^((1+p^e).factorization 2) := by
    simpa using pow_le_pow_right₀ base_one cost1
  by_cases hL : p < 3000
  · have b : screened p = true ∧ 5 ≤ p ∧ p < 3000 := ⟨prime_screened hp,hp5,hL⟩
    by_cases h1 : e=1
    · have hr := hc h1
      subst e
      rw [pow_one, pow_one]
      have hb : (1+1/(p:ℚ))/base^(simpleCost p) ≤ bonus p := by
        simp only [bonus, if_pos b, hr, if_true]
        exact le_max_of_le_right (le_max_right _ _)
      exact ((div_le_iff₀ (pow_pos bp _)).mp hb).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ base_one (simpleCost_le hp (by omega))) (by linarith [bonus_ge_one p]))
    · have hb : (1+1/(p:ℚ)^2)/base ≤ bonus p := by
        simp only [bonus, if_pos b]
        exact le_max_of_le_right (le_max_left _ _)
      calc 1+1/(p:ℚ)^e ≤ 1+1/(p:ℚ)^2 := by
             gcongr
             omega
           _ ≤ bonus p * base := (div_le_iff₀ bp).mp hb
           _ ≤ _ := mul_le_mul_of_nonneg_left min1 (by linarith [bonus_ge_one p])
  · have hpL : (3000:ℚ) ≤ p := by exact_mod_cast (show 3000 ≤ p by omega)
    have hpow : (p:ℚ) ≤ (p:ℚ)^e := by simpa using pow_le_pow_right₀ hp1 (show 1 ≤ e by omega)
    calc 1+1/(p:ℚ)^e ≤ 1+1/(3000:ℚ) := by gcongr; exact hpL.trans hpow
         _ = base := by norm_num [base]
         _ ≤ _ := min1.trans (le_mul_of_one_le_left (by positivity) (bonus_ge_one p))

end UnitaryCost


/- We combine the local envelope and the exact valuation identity. -/

namespace UnitaryCost

theorem bonus_product (T : Finset ℕ) : (∏ p ∈ T, bonus p) ≤ ∏ p ∈ Finset.range 3000, bonus p := by
  calc ∏ p ∈ T, bonus p = ∏ p ∈ T ∩ Finset.range 3000, bonus p := by
         symm
         apply Finset.prod_subset Finset.inter_subset_left
         intro p hp hpp
         have bad : ¬p<3000 := fun hl => hpp (Finset.mem_inter.mpr ⟨hp, Finset.mem_range.mpr hl⟩)
         simp [bonus, bad]
       _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
         (fun p _ => (show 0 ≤ (1:ℚ) by decide).trans (bonus_ge_one p))
         (fun p _ _ => bonus_ge_one p)

theorem weighted_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n) :
    2 ≤ (1+1/(2:ℚ)^n.factorization 2) *
      ((∏ p ∈ Finset.range 3000, bonus p)*base^(n.factorization 2+1)) := by
  conv_lhs => rw [← weight_eq h]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc ∏ p ∈ n.primeFactors.erase 2, (1+1/(p:ℚ)^n.factorization p) ≤
         ∏ p ∈ n.primeFactors.erase 2, (bonus p * base^((1+p^n.factorization p).factorization 2)) := by
           apply Finset.prod_le_prod (fun p _ => by positivity)
           intro p hp
           have hpf := Finset.mem_of_mem_erase hp
           exact local_envelope (Nat.prime_of_mem_primeFactors hpf) (large_odd_prime h3 hp)
             (factor_pos hpf) (simple_residue h h3 hpf)
       _ = (∏ p ∈ n.primeFactors.erase 2, bonus p)*base^(n.factorization 2+1) := by
             rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, cost_identity h]
       _ ≤ _ := mul_le_mul_of_nonneg_right (bonus_product _) (by norm_num [base])

theorem prime_factor_weight {p n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n)
    (hp : p ∈ n.primeFactors.erase 2) : 1+1/(p:ℚ)^n.factorization p ≤ 8/7 := by
  have hpf := Finset.mem_of_mem_erase hp
  have pe := factor_pos hpf
  have h5 := large_odd_prime h3 hp
  have h7 : (7:ℚ) ≤ (p:ℚ)^n.factorization p := by
    by_cases hbig : 7 ≤ p
    · have hp1 : (1:ℚ) ≤ p := by exact_mod_cast (show 1≤p by omega)
      exact (show (7:ℚ) ≤ p by exact_mod_cast hbig).trans
        (by simpa using pow_le_pow_right₀ hp1 (show 1≤n.factorization p by omega))
    · interval_cases p
      · have hres := simple_residue h h3 hpf
        have h2 : 2 ≤ n.factorization 5 := by
          by_contra hc
          have hh := hres (by omega)
          omega
        exact (by norm_num : (7:ℚ) ≤ 5^2).trans
          (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 5) h2)
      · norm_num at hpf
  calc 1+1/(p:ℚ)^n.factorization p ≤ 1+1/7 := by gcongr
       _ = _ := by norm_num

theorem four_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n) : 4 ≤ n.factorization 2 := by
  let T := n.primeFactors.erase 2
  have ct : T.card ≤ n.factorization 2+1 := by
    calc T.card = ∑ _p ∈ T, 1 := by simp
         _ ≤ ∑ p ∈ T, (1+p^n.factorization p).factorization 2 := by
           apply Finset.sum_le_sum
           intro p hp
           exact cost_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)) (Finset.ne_of_mem_erase hp)
         _ = _ := cost_identity h
  have hf : (2:ℚ) ≤ (1+1/(2:ℚ)^n.factorization 2)*(8/7)^(n.factorization 2+1) := by
    conv_lhs => rw [← weight_eq h]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc ∏ p ∈ T, (1+1/(p:ℚ)^n.factorization p) ≤ ∏ _p ∈ T, (8/7:ℚ) := by
           apply Finset.prod_le_prod (fun p _ => by positivity)
           exact fun _ hp => prime_factor_weight h h3 hp
         _ ≤ _ := by rw [Finset.prod_const]; exact pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 8/7) ct
  have ha := factor_pos (two_mem h)
  by_contra! hh
  generalize n.factorization 2 = a at hf ha hh
  interval_cases a <;> norm_num at hf

theorem lower_from_certificate (certificate : (∏ p ∈ Finset.range 3000, bonus p) ≤ 1844994/1000000)
    {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n) : 242 ≤ n.factorization 2 := by
  have bound := weighted_bound h h3
  have initial := four_le h h3
  set a := n.factorization 2
  have attack (lo hi : ℕ) (hl : lo ≤ a) (hh : a ≤ hi) :
      (2:ℚ) ≤ (1+1/(2:ℚ)^lo)*((1844994/1000000)*base^(hi+1)) := by
    apply bound.trans
    have hTwo : (2:ℚ)^lo ≤ 2^a := pow_le_pow_right₀ (by norm_num) hl
    have hOne : (1:ℚ)+1/2^a ≤ 1+1/2^lo := by
      exact add_le_add_right (one_div_le_one_div_of_le (by positivity) hTwo) 1
    have hBase : base^(a+1) ≤ base^(hi+1) := pow_le_pow_right₀ base_one (by omega)
    have hb : (0:ℚ) ≤ base ^ (a+1) := by norm_num [base]
    have hP : (0:ℚ) ≤ ∏ p ∈ Finset.range 3000, bonus p := Finset.prod_nonneg
      fun p _ => (show (0:ℚ) ≤ 1 by decide).trans (bonus_ge_one p)
    exact mul_le_mul hOne (mul_le_mul certificate hBase hb (by norm_num))
      (mul_nonneg hP hb) (by positivity)
  have ha : 20 ≤ a := by
    by_contra! hh
    have small := attack 4 19 initial (by omega)
    norm_num [base] at small
  by_contra! hh
  have small := attack 20 241 ha (by omega)
  norm_num [base] at small

end UnitaryCost


namespace UnitaryCost

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def chunk (start len : ℕ) : ℚ :=
  ((List.range len).map (fun j => bonus (start+j))).prod

theorem chunk_prod (s k : ℕ) :
    chunk s k = ∏ j ∈ Finset.range k, bonus (s+j) := by
  induction k with
  | zero => simp [chunk]
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih]
    simp [chunk, List.range_succ]

theorem grouped (k : ℕ) : (∏ p ∈ Finset.range (k*100), bonus p) =
    ∏ i ∈ Finset.range k, chunk (i*100) 100 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.prod_range_add, ih, Finset.prod_range_succ (fun i => chunk (i*100) 100), chunk_prod]

theorem block_0 : chunk 0 100 ≤ 15728820890/10000000000 := by decide +kernel

theorem block_1 : chunk 100 100 ≤ 10624352736/10000000000 := by decide +kernel

theorem block_2 : chunk 200 100 ≤ 10234530658/10000000000 := by decide +kernel

theorem block_3 : chunk 300 100 ≤ 10210512104/10000000000 := by decide +kernel

theorem block_4 : chunk 400 100 ≤ 10125386946/10000000000 := by decide +kernel

theorem block_5 : chunk 500 100 ≤ 10064191037/10000000000 := by decide +kernel

theorem block_6 : chunk 600 100 ≤ 10081875963/10000000000 := by decide +kernel

theorem block_7 : chunk 700 100 ≤ 10057394775/10000000000 := by decide +kernel

theorem block_8 : chunk 800 100 ≤ 10042684885/10000000000 := by decide +kernel

theorem block_9 : chunk 900 100 ≤ 10019613843/10000000000 := by decide +kernel

theorem block_10 : chunk 1000 100 ≤ 10034105198/10000000000 := by decide +kernel

theorem block_11 : chunk 1100 100 ≤ 10020599856/10000000000 := by decide +kernel

theorem block_12 : chunk 1200 100 ≤ 10024798885/10000000000 := by decide +kernel

theorem block_13 : chunk 1300 100 ≤ 10008143427/10000000000 := by decide +kernel

theorem block_14 : chunk 1400 100 ≤ 10010857984/10000000000 := by decide +kernel

theorem block_15 : chunk 1500 100 ≤ 10006049750/10000000000 := by decide +kernel

theorem block_16 : chunk 1600 100 ≤ 10013653594/10000000000 := by decide +kernel

theorem block_17 : chunk 1700 100 ≤ 10009332330/10000000000 := by decide +kernel

theorem block_18 : chunk 1800 100 ≤ 10006264173/10000000000 := by decide +kernel

theorem block_19 : chunk 1900 100 ≤ 10003523336/10000000000 := by decide +kernel

theorem block_20 : chunk 2000 100 ≤ 10006210337/10000000000 := by decide +kernel

theorem block_21 : chunk 2100 100 ≤ 10004038750/10000000000 := by decide +kernel

theorem block_22 : chunk 2200 100 ≤ 10004320772/10000000000 := by decide +kernel

theorem block_23 : chunk 2300 100 ≤ 10002663863/10000000000 := by decide +kernel

theorem block_24 : chunk 2400 100 ≤ 10001479973/10000000000 := by decide +kernel

theorem block_25 : chunk 2500 100 ≤ 10001733572/10000000000 := by decide +kernel

theorem block_26 : chunk 2600 100 ≤ 10001275178/10000000000 := by decide +kernel

theorem block_27 : chunk 2700 100 ≤ 10000898630/10000000000 := by decide +kernel

theorem block_28 : chunk 2800 100 ≤ 10000363218/10000000000 := by decide +kernel

theorem block_29 : chunk 2900 100 ≤ 10000147851/10000000000 := by decide +kernel

def upper (i : ℕ) : ℚ :=
  (([15728820890, 10624352736, 10234530658, 10210512104, 10125386946, 10064191037, 10081875963, 10057394775, 10042684885, 10019613843, 10034105198, 10020599856, 10024798885, 10008143427, 10010857984, 10006049750, 10013653594, 10009332330, 10006264173, 10003523336, 10006210337, 10004038750, 10004320772, 10002663863, 10001479973, 10001733572, 10001275178, 10000898630, 10000363218, 10000147851] : List ℕ).getD i 0 : ℚ)/10000000000

theorem all_blocks (i : ℕ) (hi : i < 30) : chunk (i*100) 100 ≤ upper i := by
  interval_cases i
  · exact block_0
  · exact block_1
  · exact block_2
  · exact block_3
  · exact block_4
  · exact block_5
  · exact block_6
  · exact block_7
  · exact block_8
  · exact block_9
  · exact block_10
  · exact block_11
  · exact block_12
  · exact block_13
  · exact block_14
  · exact block_15
  · exact block_16
  · exact block_17
  · exact block_18
  · exact block_19
  · exact block_20
  · exact block_21
  · exact block_22
  · exact block_23
  · exact block_24
  · exact block_25
  · exact block_26
  · exact block_27
  · exact block_28
  · exact block_29

theorem certificate : (∏ p ∈ Finset.range 3000, bonus p) ≤ 1844994/1000000 := by
  rw [show 3000=30*100 by decide, grouped]
  calc ∏ i ∈ Finset.range 30, chunk (i*100) 100 ≤ ∏ i ∈ Finset.range 30, upper i := by
         apply Finset.prod_le_prod _ (fun i hi => all_blocks i (Finset.mem_range.mp hi))
         intro i _
         rw [chunk_prod]
         exact Finset.prod_nonneg fun j _ => (show 0 ≤ (1:ℚ) by decide).trans (bonus_ge_one _)
       _ ≤ _ := by decide +kernel

end UnitaryCost

namespace UnitaryCost

theorem lower_two_exponent {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n) :
    242 ≤ n.factorization 2 := lower_from_certificate certificate h h3

theorem lower_branch {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n)
    (branch : n.factorization 2 % 8 = 4) : 244 ≤ n.factorization 2 := by
  have := lower_two_exponent h h3
  omega

end UnitaryCost

#print axioms UnitaryCost.cost_identity
#print axioms UnitaryCost.local_envelope
#print axioms UnitaryCost.certificate
#print axioms UnitaryCost.lower_two_exponent
#print axioms UnitaryCost.lower_branch
