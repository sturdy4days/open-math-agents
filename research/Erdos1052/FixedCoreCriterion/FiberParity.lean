import PrimeTerminal

/-! Dyadic widths of primes in a fiber of the odd part of the successor. -/
namespace TerminalBudget
open Finset

private theorem two_pow_mod_three (n : ℕ) :
    2^n % 3 = if n % 2 = 0 then 1 else 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split <;> split <;> omega

private theorem fiber_shift {s d : ℕ} (h : oddpart s = d) :
    2^cost s*d = 1+s := by
  have eqn := Nat.ordProj_mul_ordCompl_eq_self (1+s) 2
  change 2^cost s*oddpart s=1+s at eqn
  simpa only [h] using eqn

/-- For a nontrivial odd factor, primality excludes a zero residue modulo three.
Consequently its residue determines the parity of the width. -/
theorem fiber_prime_parity {s d : ℕ} (prime : s.Prime) (hd : 1 < d)
    (common : oddpart s = d) (ht : d % 3 ≠ 0) :
    0 < cost s ∧ ((cost s % 2 = 1) ↔ d % 3 = 1) := by
  have oddD : Odd d := by
    rw [← common]
    exact Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two (show 1+s ≠ 0 by omega))
  have shift := fiber_shift common
  have noThree : s ≠ 3 := by
    rintro rfl
    have dvd : d ∣ 4 := ⟨2^cost 3,by simpa [Nat.mul_comm] using shift.symm⟩
    have le := Nat.le_of_dvd (by decide : 0 < 4) dvd
    obtain ⟨u,hu⟩ := oddD
    interval_cases d <;> omega
  have positive : 0 < cost s := by
    by_contra! hh
    rw [Nat.le_zero.mp hh, pow_zero, one_mul] at shift
    obtain ⟨u,hu⟩ := oddD
    have he : 2 ∣ s := by omega
    have two := (Nat.prime_dvd_prime_iff_eq Nat.prime_two prime).mp he
    omega
  have ns : s % 3 ≠ 0 := by
    intro h
    exact noThree ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp (Nat.dvd_of_mod_eq_zero h)).symm
  have eqn := congrArg (· % 3) shift
  change (2 ^ cost s * d) % 3 = (1 + s) % 3 at eqn
  rw [Nat.mul_mod,two_pow_mod_three] at eqn
  refine ⟨positive,?_⟩
  split at eqn <;> rcases (show d % 3 = 1 ∨ d % 3 = 2 by omega) with h|h <;>
    rw [h] at eqn <;> norm_num at eqn <;> omega

private theorem width_sum {F : Finset ℕ} {b d : ℕ}
    (common : ∀ s ∈ F, oddpart s = d)
    (width : ∀ s ∈ F, ∃ w : ℕ, 0 < w ∧ 2*w = cost s + b) :
    F.card*(F.card+1) ≤ (∑ s ∈ F, cost s) + F.card*b := by
  let rank := fun s => (cost s + b) / 2
  have rank_spec (s : ℕ) (hs : s ∈ F) : 0 < rank s ∧ 2*rank s = cost s + b := by
    obtain ⟨w,hw,eqn⟩ := width s hs
    dsimp [rank]
    omega
  have inj : Set.InjOn rank (F : Set ℕ) := by
    intro x hx y hy eqn
    have X := (rank_spec x hx).2
    have Y := (rank_spec y hy).2
    have equal : cost x = cost y := by omega
    have ax := fiber_shift (common x hx)
    have ay := fiber_shift (common y hy)
    rw [equal] at ax
    omega
  have h := distinct_positive_costs (F.image rank) (by
    intro i hi
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
    exact (rank_spec s hs).1)
  rw [card_image_of_injOn inj,sum_image inj] at h
  calc
    F.card*(F.card+1) ≤ 2 * ∑ s ∈ F, rank s := h
    _ = ∑ s ∈ F, (cost s+b) := by rw [mul_sum]; exact sum_congr rfl fun s hs => (rank_spec s hs).2
    _ = _ := by simp [sum_add_distrib]

/-- Distinct odd widths start at 1, so a fiber of size h costs at least h². -/
theorem fiber_one_width {F : Finset ℕ} {d : ℕ} (hd : 1 < d)
    (prime : ∀ s ∈ F, s.Prime) (common : ∀ s ∈ F, oddpart s = d) (res : d % 3 = 1) :
    F.card^2 ≤ ∑ s ∈ F, cost s := by
  have bound := width_sum (b := 1) common (by
    intro s hs
    have h := (fiber_prime_parity (prime s hs) hd (common s hs) (by omega)).2.mpr res
    exact ⟨(cost s+1)/2,by omega,by omega⟩)
  nlinarith

/-- Distinct positive even widths start at 2, so their total is at least h(h+1). -/
theorem fiber_two_width {F : Finset ℕ} {d : ℕ} (hd : 1 < d)
    (prime : ∀ s ∈ F, s.Prime) (common : ∀ s ∈ F, oddpart s = d) (res : d % 3 = 2) :
    F.card*(F.card+1) ≤ ∑ s ∈ F, cost s := by
  have bound := width_sum (b := 0) common (by
    intro s hs
    obtain ⟨pos,par⟩ := fiber_prime_parity (prime s hs) hd (common s hs) (by omega)
    have notodd : ¬ cost s % 2 = 1 := fun h => by have := par.mp h; omega
    exact ⟨cost s/2,by omega,by omega⟩)
  simpa using bound

#print axioms fiber_prime_parity
#print axioms fiber_one_width
#print axioms fiber_two_width
end TerminalBudget
