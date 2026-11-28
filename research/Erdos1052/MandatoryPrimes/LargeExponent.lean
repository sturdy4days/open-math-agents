import RankBound
import ComponentCount

/-! # A large 3-adic exponent forces high rank and a large 2-part. -/

namespace SevenForce
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

/-- A 3-adic exponent of 674 already forces at least ten prime factors, and
hence at least eight factors of 2, for any unitary perfect number. -/
theorem large_three_rank {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n) (hthree : 674≤n.factorization 3) :
    10≤n.primeFactors.card ∧ 8≤n.factorization 2 := by
  have high : 10≤n.primeFactors.card := by
    by_contra! small
    let d := fun p => p^n.factorization p
    have pos (p : ℕ) (hp : p∈n.primeFactors) : 0<d p :=
      Nat.pow_pos (Nat.prime_of_mem_primeFactors hp).pos
    have sum : (∏ p∈n.primeFactors,(d p+1))=2*(∏ p∈n.primeFactors,d p) := by
      simpa [d,Nat.add_comm,prod_primeFactors_pow_self unit.2.ne'] using prod_eq_two_mul unit
    have mem : 3∈n.primeFactors := by
      rw [← Nat.support_factorization,Finsupp.mem_support_iff]
      omega
    have hb : 3^n.factorization 3 ≤ 18^256 := component_bound_nine pos (by omega) sum mem
    have lo := Nat.pow_le_pow_right (by decide : 0<3) hthree
    have hi : (18:ℕ)^256 < 3^674 := by decide +kernel
    omega
  have hr := primeFactors_card_le unit
  exact ⟨high,by omega⟩

end SevenForce
