import Registered241
import Range257All

/-! Small prime factors of the odd part of the exponent of 2. -/

namespace Exponent257

theorem four_possible {n r : ℕ} (H : ChaseCase n) (he : n.factorization 257 % 32 = 0)
    (hr : r.Prime) (hd : r ∣ padicValNat 2 n / 8) :
    409 ≤ r ∨ r = 241 ∨ r = 293 ∨ r = 311 ∨ r = 349 := by
  by_cases h : 409 ≤ r
  · exact Or.inl h
  right
  have hl := (actual_lower H he).2.1 r hr hd
  have finite : ∀ x : Fin 409, 241 ≤ x.val → x.val.Prime →
      x.val = 241 ∨ x.val = 293 ∨ x.val = 311 ∨ x.val = 349 ∨ x.val ∈ range257Excluded := by decide +kernel
  rcases finite ⟨r,by omega⟩ hl hr with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact (excluded_range H.perfect H.single H.residue h hd).elim

theorem two_distinct_lower {n p q : ℕ} (H : ChaseCase n) (he : n.factorization 257 % 32 = 0)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hpdiv : p ∣ padicValNat 2 n / 8) (hqdiv : q ∣ padicValNat 2 n / 8) :
    564904 ≤ padicValNat 2 n := by
  have pmin := (actual_lower H he).2.1 p hp hpdiv
  have qcases := four_possible H he hq hqdiv
  have qmin : 293 ≤ q := by omega
  have hprod := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hd := hprod.mul_dvd_of_dvd_of_dvd hpdiv hqdiv
  have a0 := (actual_lower H he).1
  have hle := Nat.le_of_dvd (show 0 < padicValNat 2 n / 8 by omega) hd
  have hmul := Nat.mul_le_mul pmin qmin
  omega

#print axioms four_possible
#print axioms two_distinct_lower
end Exponent257
