import CoreTrace00
import CoreTrace01
import CoreTrace02
import CoreTrace03
import CoreTrace04
import CoreTrace05
import CoreTrace06
import CoreTrace07
import CoreTrace08
import BinaryRootActual

/-! Lower bounds for both odd seed factors in the unique repeated-prime 257 case. -/

namespace Exponent257
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000

theorem every_core_seed_prime {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257)
    (he : n.factorization 257 % 32 = 0) (ha : padicValNat 2 n % 16 = 8)
    (hq : q.Prime) (h2 : 2 < q) (h257 : q ≠ 257) (hd : q ∣ 257^n.factorization 257+1) :
    3348481 ≤ q := by
  have H : ChaseCase n := ⟨hn,hs,ha⟩
  have hl := (actual_lower H he).1
  have f := ExpoFive257.five_of_large H he (by omega)
  have five := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 5 by decide,f,hn.2.ne'⟩
  have v := thousand_twenty_four H he five
  obtain ⟨j,hj⟩ := core_root_stride H he hq h2 h257 hd
  by_contra! hlt
  have qP := H.core_root hq h2 hd
  have eq : q=6144*j+1 := by omega
  rw [eq] at qP hd
  by_cases hi0 : j ≤ 64
  · exact coreGroup0 H five v qP hd (by omega) hi0
  by_cases hi1 : j ≤ 128
  · exact coreGroup1 H five v qP hd (by omega) hi1
  by_cases hi2 : j ≤ 192
  · exact coreGroup2 H five v qP hd (by omega) hi2
  by_cases hi3 : j ≤ 256
  · exact coreGroup3 H five v qP hd (by omega) hi3
  by_cases hi4 : j ≤ 320
  · exact coreGroup4 H five v qP hd (by omega) hi4
  by_cases hi5 : j ≤ 384
  · exact coreGroup5 H five v qP hd (by omega) hi5
  by_cases hi6 : j ≤ 448
  · exact coreGroup6 H five v qP hd (by omega) hi6
  by_cases hi7 : j ≤ 512
  · exact coreGroup7 H five v qP hd (by omega) hi7
  exact coreGroup8 H five v qP hd (by omega) (by omega)

theorem both_seed_primes {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257)
    (he : n.factorization 257 % 32 = 0) (ha : padicValNat 2 n % 16 = 8)
    (hq : q.Prime) (h2 : 2 < q) (h257 : q ≠ 257)
    (hd : q ∣ 2^(padicValNat 2 n)+1 ∨ q ∣ 257^n.factorization 257+1) : 2071393 ≤ q := by
  rcases hd with hb | hc
  · exact every_binary_seed_prime hn hs he ha hq hb h257
  · have := every_core_seed_prime hn hs he ha hq h2 h257 hc
    omega

#print axioms every_core_seed_prime
#print axioms both_seed_primes
end Exponent257
