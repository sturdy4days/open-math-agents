import KernelLedger
import GridFiveMixed

/-! The two available factors of three control the combined prices of terminals
congruent to two modulo three. Seventeen itself spends both factors. -/
namespace CoreTwoFive
open Finset SevenForce

private theorem count_bad {B : Finset ℕ} (bad : ∀ p ∈ B, p%3=2) : B.card ≤ spend 3 B := by
  calc
    _ = ∑ _ ∈ B, 1 := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      exact Nat.prime_three.factorization_pos_of_dvd (by omega : p+1 ≠ 0) (by have := bad p hp; omega)

private theorem price_nonneg {p : ℕ} (big : 5 < p) : 0 ≤ gain p * price p := by
  apply mul_nonneg (by unfold gain; positivity)
  exact zero_le_one.trans (price_one p (by omega))

private theorem prod_cap {B : Finset ℕ} {t : ℕ} {r : ℚ}
    (pos : ∀ p ∈ B, 0 ≤ gain p * price p) (cap : ∀ p ∈ B, gain p * price p ≤ r)
    (one : 1 ≤ r) (count : B.card ≤ t) :
    (∏ p ∈ B, gain p * price p) ≤ r^t := by
  calc
    _ ≤ ∏ _ ∈ B, r := prod_le_prod pos cap
    _ = r^B.card := by simp
    _ ≤ _ := pow_le_pow_right₀ one count

private theorem single_of_count {a f : ℕ} {S B : Finset ℕ} (h : Kernel a f S)
    (sub : B ⊆ S) (bad : ∀ p ∈ B, p%3=2) (count : B.card ≤ 1) :
    (∏ p ∈ B, gain p * price p) ≤ 1122/1000 := by
  have hn p (hp : p ∈ B) := h.ordinary p (sub hp)
  have c := prod_cap (fun p hp => price_nonneg (hn p hp).2)
    (fun p hp => bad_wallet_le (hn p hp).2 (hn p hp).1 (bad p hp)) (by norm_num) count
  simpa only [pow_one] using c

theorem bad_product_single {a f : ℕ} {S B : Finset ℕ} (h : Kernel a f S)
    (sub : B ⊆ S) (bad : ∀ p ∈ B, p%3=2) (budget : spend 3 B ≤ 1) :
    (∏ p ∈ B, gain p * price p) ≤ 1122/1000 :=
  single_of_count h sub bad ((count_bad bad).trans budget)

theorem bad_product_double {a f : ℕ} {S B : Finset ℕ} (h : Kernel a f S)
    (sub : B ⊆ S) (bad : ∀ p ∈ B, p%3=2) :
    (∏ p ∈ B, gain p * price p) ≤ (1122/1000:ℚ)*(1055/1000) := by
  have hs := ledger_three h
  have hsp := spend_mono (q:=3) sub
  have budget : spend 3 B ≤ 2 := by omega
  have count : B.card ≤ 2 := (count_bad bad).trans budget
  have hn p (hp : p ∈ B) := h.ordinary p (sub hp)
  by_cases b17 : 17 ∈ B
  · have e := add_sum_erase B (fun p => val 3 (p+1)) b17
    change val 3 (17+1) + spend 3 (B.erase 17) = spend 3 B at e
    have v : val 3 (17+1) = 2 := by decide +kernel
    have small := count_bad (B:=B.erase 17) (fun p hp => bad p (mem_of_mem_erase hp))
    rw [card_erase_of_mem b17] at small
    exact (single_of_count h sub bad (by omega)).trans (by norm_num)
  by_cases b11 : 11 ∈ B
  · let T := B.erase 11
    have tsub : T ⊆ B := erase_subset ..
    have tcount : T.card ≤ 1 := by dsimp [T]; rw [card_erase_of_mem b11]; omega
    have tcap p (hp : p ∈ T) : gain p * price p ≤ 1055/1000 :=
      bad_wallet_le_except (hn p (tsub hp)).2 (hn p (tsub hp)).1
        (bad p (tsub hp)) (ne_of_mem_erase hp) (fun e => b17 (e ▸ tsub hp))
    have tc := prod_cap (fun p hp => price_nonneg (hn p (tsub hp)).2) tcap (by norm_num) tcount
    rw [pow_one] at tc
    rw [←mul_prod_erase B (fun p => gain p*price p) b11]
    apply mul_le_mul (bad_wallet_le (hn 11 b11).2 (hn 11 b11).1 (bad 11 b11)) tc
    · exact prod_nonneg (fun p hp => price_nonneg (hn p (tsub hp)).2)
    · norm_num
  · have cap p (hp : p ∈ B) : gain p * price p ≤ 1055/1000 :=
      bad_wallet_le_except (hn p hp).2 (hn p hp).1 (bad p hp)
        (fun e => b11 (e ▸ hp)) (fun e => b17 (e ▸ hp))
    exact (prod_cap (fun p hp => price_nonneg (hn p hp).2) cap (by norm_num) count).trans
      (by norm_num)

end CoreTwoFive
