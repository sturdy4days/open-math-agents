import CostBudget
import Envelope

/-! We combine the local envelope and the exact valuation identity. -/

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
