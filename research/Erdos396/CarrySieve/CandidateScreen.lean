import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1

/-! An exact per-parameter test and a one-prime certificate for a failed row. -/
namespace CandidateScreen
open Finset Nat
open OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1

def modulus := 2431 * Nat.factorial 18
def endpoint (t : ℕ) := modulus*(t+1)-1
def residual (t i : ℕ) := modulus/(i+1)*(t+1)-1
def carries (n p : ℕ) := ((Ico 1 (Nat.log p (n+n)+1)).filter fun a =>
  p^a ≤ n % p^a + n % p^a).card
def works (t : ℕ) := ∀ i ∈ range 18, ∀ p ∈ (residual t i).primeFactors,
  (residual t i).factorization p ≤ carries (endpoint t) p

theorem registered : H2 ↔ ∃ t, works t := Iff.rfl

private theorem decomp (t i : ℕ) (hi : i∈range 18) :
    endpoint t-i=(i+1)*residual t i :=
  term_decomposition (Nat.succ_pos t) (coefficients i hi).1 (coefficients i hi).2.1

theorem residual_pos (t i : ℕ) (hi : i∈range 18) : 0<residual t i := by
  have h : 2≤ modulus/(i+1) := (coefficients i hi).2.1
  have b : modulus/(i+1) ≤ modulus/(i+1)*(t+1) := Nat.le_mul_of_pos_right (modulus/(i+1)) (Nat.succ_pos t)
  unfold residual; omega

theorem carry_formula (n : ℕ) {p : ℕ} (hp : p.Prime) :
    n.centralBinom.factorization p = carries n p := by
  rw [centralBinom_eq_two_mul_choose, two_mul]
  exact factorization_choose' hp (Nat.lt_succ_self _)

theorem faithful_at (t : ℕ) : works t ↔
    (endpoint t).descFactorial 18 ∣ (endpoint t).centralBinom := by
  have split : (endpoint t).descFactorial 18 =
      Nat.factorial 18 * ∏i∈range 18, residual t i := by
    rw [Nat.descFactorial_eq_prod_range, prod_congr rfl (decomp t), prod_mul_distrib,
      prod_range_add_one_eq_factorial]
  rw [split]
  obtain ⟨fixed,cop,pairs⟩ := separation t
  constructor
  · intro h
    apply (Nat.coprime_prod_right_iff.mpr cop).mul_dvd_of_dvd_of_dvd fixed
    change (∏ i ∈ range 18,residual t i) ∣ (endpoint t).centralBinom
    rw [← lcm_eq_prod (f:=residual t) pairs]
    apply Finset.lcm_dvd
    intro i hi
    apply (Nat.factorization_le_iff_dvd (residual_pos t i hi).ne' (Nat.centralBinom_pos _).ne').mp
    intro p
    by_cases m : p∈(residual t i).primeFactors
    · rw [carry_formula _ (Nat.prime_of_mem_primeFactors m)]; exact h i hi p m
    · have h0 : (residual t i).factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      simp [h0]
  · intro h i hi p hmem
    have fac := (dvd_prod_of_mem (residual t) hi).trans ((dvd_mul_left _ _).trans h)
    rw [← carry_formula _ (Nat.prime_of_mem_primeFactors hmem)]
    exact (Nat.factorization_le_iff_dvd (residual_pos t i hi).ne' (Nat.centralBinom_pos _).ne').mpr fac p

theorem no_carries {n p i : ℕ} (pos : 0<p) (res : n % p = i) (low : i+i<p)
    (large : n+n<p^2) : carries n p = 0 := by
  rw [carries, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a ha yes
  obtain ⟨one,_⟩ := mem_Ico.mp ha
  by_cases eq : a=1
  · subst a; simp [res, Nat.not_le_of_gt low] at yes
  · have scale := Nat.pow_le_pow_right pos (show 2≤a by omega)
    have a0 := Nat.mod_le n (p^a)
    omega

theorem reject {t i p : ℕ} (hi : i∈range 18) (hp : p.Prime)
    (div : p∣residual t i) (low : i+i<p) (large : endpoint t + endpoint t < p^2) :
    ¬works t := by
  intro h
  have d := decomp t i hi
  have greater : i≤endpoint t := by
    have bound : 18≤ modulus := by decide
    have scale : modulus ≤ modulus*(t+1) := Nat.le_mul_of_pos_right modulus (Nat.succ_pos t)
    have lim := mem_range.mp hi
    unfold endpoint; omega
  have eq : endpoint t=(i+1)*residual t i+i := by omega
  have pd : p∣(i+1)*residual t i := div.mul_left _
  have rem : endpoint t % p=i := by
    rw [eq, Nat.add_mod, Nat.mod_eq_zero_of_dvd pd, Nat.zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega)]
  have hq := residual_pos t i hi
  have m := Nat.mem_primeFactors.mpr ⟨hp,div,hq.ne'⟩
  have impossible := h i hi p m
  rw [no_carries hp.pos rem low large] at impossible
  have positive := hp.factorization_pos_of_dvd hq.ne' div
  omega

#print axioms faithful_at
#print axioms reject
end CandidateScreen
