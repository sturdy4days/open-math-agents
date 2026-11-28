import OddExponent
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! A binary exponent restriction via the supplementary law of quadratic reciprocity. -/

namespace OddExponent

theorem exclude_double_plus_one {n t z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % 2 = 1)
    (ht : 1 < t) (ht4 : t % 4 = 1) (hprime : (2*t+1).Prime)
    (hz : z.Prime) (hz3 : 3 < z) (hzt : z ^ 2 ∣ t + 1) : ¬ t ∣ padicValNat 2 n := by
  let q := 2*t+1
  have hq : q = 2*t+1 := rfl
  have hq8 : q % 8 = 3 := by omega
  have : Fact q.Prime := ⟨hprime⟩
  have hsym : legendreSym q 2 = -1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> omega
  have hpow := legendreSym.eq_pow q 2
  rw [hsym, show q / 2 = t by omega] at hpow
  have he : (2 : ZMod q)^t = -1 := by simpa using hpow.symm
  apply exclude (q := q) (z := z) hn hs ha hprime (by omega) hz hz3
  · apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [he]
    simp
  · have hh : q+1 = 2*(t+1) := by omega
    rw [hh]
    exact dvd_mul_of_dvd_right hzt 2

theorem exclude_49_mod_100 {n t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % 2 = 1)
    (ht : t % 100 = 49) (hq : (2*t+1).Prime) : ¬ t ∣ padicValNat 2 n := by
  apply exclude_double_plus_one (z := 5) hn hs ha (by omega) (by omega) hq (by decide) (by decide)
  norm_num [Nat.dvd_iff_mod_eq_zero]
  omega

#print axioms exclude_double_plus_one
#print axioms exclude_49_mod_100
end OddExponent
