import PrimeCoreRegistered
import EmptyCore

namespace PrimeCore

theorem remaining_prime {q : ℕ} (pr : q.Prime) (big : 3<q) (n5 : q≠5) (n7 : q≠7)
    (hi : q<401) : 11≤q ∧ q≤397 := by
  constructor
  · by_contra! small
    interval_cases q <;> contradiction
  · by_contra! large
    obtain rfl | rfl | rfl : q=398 ∨ q=399 ∨ q=400 := by omega
    all_goals norm_num at pr

/-- For every second exponent, the second repeated odd prime of a nonempty
registered core with first component 3² belongs to one fixed finite interval. -/
theorem registered_prime_range {q f : ℕ} (pr : q.Prime) (big : 3<q) (hf : 2≤f)
    (yes : (exponents (9*q^f)).Nonempty) : 11≤q ∧ q≤397 := by
  apply remaining_prime pr big
  · rintro rfl
    have empty : exponents (9*5^f)=∅ := CoreTwoFive.registered_core_empty f hf
    exact (Set.nonempty_iff_ne_empty.mp yes) empty
  · rintro rfl
    exact (Set.nonempty_iff_ne_empty.mp yes) (registered_seven_empty hf)
  · by_contra! lo
    exact (Set.nonempty_iff_ne_empty.mp yes) (registered_large_prime_empty pr lo hf)

end PrimeCore
