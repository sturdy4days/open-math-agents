import KernelLedger
import GridBasics
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! At most seven ordinary primes can occur when the binary exponent is at most eight. -/
namespace CoreTwoFive
open SevenForce Finset

theorem ordinary_card {a f : ℕ} {S : Finset ℕ} (h : Kernel a f S) :
    S.card + 1 ≤ a := by
  have bound : S.card ≤ spend 2 S := by
    calc
      _ = ∑ _ ∈ S, 1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro p hp
        obtain ⟨prime,big⟩ := h.ordinary p hp
        exact Nat.prime_two.factorization_pos_of_dvd (by omega : p+1 ≠ 0)
          (even_iff_two_dvd.mp (prime.odd_of_ne_two (by omega)).add_one)
  have full := ledger_two h
  omega

theorem ordinary_coarse {a f : ℕ} {S : Finset ℕ} (h : Kernel a f S) :
    (∏ p ∈ S, gain p) ≤ (8/7:ℚ)^(a-1) := by
  have counts := ordinary_card h
  calc
    _ ≤ ∏ _ ∈ S, (8/7:ℚ) := by
      apply prod_le_prod (fun p _ => by unfold gain; positivity)
      intro p hp
      obtain ⟨prime,big⟩ := h.ordinary p hp
      have lo : 7 ≤ p := by
        by_contra! hh
        have eq : p=6 := by omega
        exact (by decide : ¬Nat.Prime 6) (eq ▸ prime)
      have b : (7:ℚ) ≤ p := by exact_mod_cast lo
      exact (div_le_iff₀ (by linarith : (0:ℚ)<p)).mpr (by linarith)
    _ = (8/7:ℚ)^S.card := by rw [prod_const]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

private def smallPrimes : Finset ℕ := {7,11,13,17}
private def excess (p : ℕ) : ℚ := if p∈smallPrimes then gain p / (20/19) else 1

private theorem small_gain_one {p : ℕ} (hp : p ∈ smallPrimes) : 1 ≤ gain p / (20/19) := by
  simp only [smallPrimes,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> norm_num [gain]

theorem ordinary_seven {a f : ℕ} {S : Finset ℕ} (h : Kernel a f S) (count : S.card≤7) :
    (∏ p ∈ S, gain p) ≤ (20/19:ℚ)^7 *
      ((8/7)/(20/19))*((12/11)/(20/19))*((14/13)/(20/19))*((18/17)/(20/19)) := by
  have maj : ∀ p ∈ S, gain p ≤ (20/19)*excess p := by
    intro p hp
    obtain ⟨prime,big⟩ := h.ordinary p hp
    by_cases inside : p ∈ smallPrimes
    · simp only [excess,if_pos inside]
      linarith
    · have lb : 19 ≤ p := by
        by_contra! low
        have classify : ∀ x : Fin 19, 5<x.val → x.val.Prime → x.val ∈ smallPrimes := by decide +kernel
        exact inside (classify ⟨p,low⟩ big prime)
      have lo : (19:ℚ) ≤ p := by exact_mod_cast lb
      simp only [excess,if_neg inside,mul_one]
      exact (div_le_iff₀ (by linarith : (0:ℚ)<p)).mpr (by linarith)
  have ecap : ∏ p ∈ S, excess p ≤ ∏ p ∈ smallPrimes, gain p/(20/19) := by
    have eq : ∏ p∈S, excess p = ∏ p∈S.filter (· ∈ smallPrimes), gain p/(20/19) := by
      rw [prod_filter]
      rfl
    rw [eq]
    apply prod_le_prod_of_subset_of_one_le
    · exact fun p hp => (mem_filter.mp hp).2
    · intro p hp
      exact zero_le_one.trans (small_gain_one (mem_filter.mp hp).2)
    · intro p hp _
      exact small_gain_one hp
  have ep : 0 ≤ ∏ p ∈ S, excess p :=
    prod_nonneg fun p _ => by
      by_cases inside : p ∈ smallPrimes
      · simpa [excess,inside] using (zero_le_one.trans (small_gain_one inside))
      · simp [excess,inside]
  have cap := prod_le_prod (fun p _ => by unfold gain; positivity) maj
  rw [prod_mul_distrib,prod_const] at cap
  apply cap.trans
  calc
    _ ≤ (20/19:ℚ)^7 * ∏ p ∈ smallPrimes, gain p/(20/19) :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) count) ecap ep (by norm_num)
    _ = _ := by norm_num [smallPrimes,gain,prod_insert,prod_singleton]

end CoreTwoFive
