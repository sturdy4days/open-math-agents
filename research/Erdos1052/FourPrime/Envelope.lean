import Mathlib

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
