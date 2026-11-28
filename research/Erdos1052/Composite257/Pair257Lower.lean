import Pair257Product
import FourPossibilities
import Range257Late
import Ex257Rows1

/-! The binary exponent is at least 818056 if its odd part has two distinct prime divisors. -/

namespace Exponent257

theorem prime_shortlisted {n r : ℕ} (H : ChaseCase n) (he : n.factorization 257 % 32 = 0)
    (hr : r.Prime) (hm : r ∣ padicValNat 2 n / 8) : shortlisted r := by
  unfold shortlisted
  obtain hh | h | h | h | h := four_possible H he hr hm
  · by_cases big : 431 ≤ r
    · omega
    have finite : ∀ x : Fin 431, 409 ≤ x.val → x.val.Prime →
        x.val = 409 ∨ x.val = 419 ∨ x.val = 421 := by decide +kernel
    rcases finite ⟨r,by omega⟩ hh hr with rfl | rfl | rfl
    · exact (case409 H hm).elim
    · exact (case419 H hm).elim
    · exact (Range257Late.excludes421 H hm).elim
  all_goals omega

theorem two_distinct_818056 {n p q : ℕ} (H : ChaseCase n) (he : n.factorization 257 % 32 = 0)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hpm : p ∣ padicValNat 2 n / 8) (hqm : q ∣ padicValNat 2 n / 8) :
    818056 ≤ padicValNat 2 n := by
  have product := shortlisted_product H hp hq hpq hpm hqm
    (prime_shortlisted H he hp hpm) (prime_shortlisted H he hq hqm)
  have hd := ((Nat.coprime_primes hp hq).mpr hpq.ne).mul_dvd_of_dvd_of_dvd hpm hqm
  have ha := H.residue
  have hh := (actual_lower H he).1
  have hle := Nat.le_of_dvd (show 0 < padicValNat 2 n / 8 by omega) hd
  omega

#print axioms two_distinct_818056
end Exponent257
