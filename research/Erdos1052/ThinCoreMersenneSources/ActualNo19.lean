import AutomaticExtension
import PriorNo19Core

/-! A composition of @adammcarter’s earlier five-chain reduction #1159,
no-19 reduction #1940, and zero-exponent proofs #3390 and #3401. The one
source imported as `PriorNo19Core` is the complete accepted #3401 proof and
contains all three zero-exponent and shrinking lemmas used below. -/
namespace ThinExtensions
open Finset

/-- The arithmetic and score assumptions alone force 19 to divide the unitary
perfect number. The seed required by the historical no-19 proof is automatic. -/
theorem actual_nineteen {n : ℕ} {S : Finset ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (core : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ok : Admissible S)
    (four : 4 ∣ padicValNat 2 n) : 19 ∣ n := by
  have pos := unitary_padic_pos up
  have sixteen := thin_core_sixteen up core ok four
  have high : 9 < padicValNat 2 n := by omega
  obtain ⟨five,seven,p,pm,_,pd,out⟩ := actual_five_chain up core ok high
  have geom (z : ℕ) (hz : z∈S) := (ok.1 z hz).2
  have seed := (automatic_extension up core ok four S (by rfl) ok).1
  have m5 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5),five,up.2.ne'⟩
  have s5 := small_prime_simple up core ok m5 (by decide) (by decide)
  have m3 := simple_child_mem up m5 s5 Nat.prime_three (by decide) (by decide)
  have three := Nat.dvd_of_mem_primeFactors m3
  by_contra missing
  obtain low | ⟨d79,d13,small,branch⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H2_R1.core_without_19 up core geom ok.2 four
      five seven missing ⟨p,Nat.prime_of_mem_primeFactors pm,Nat.dvd_of_mem_primeFactors pm,out S (by rfl) ok,pd⟩
  · omega
  have both : 631∣n ∧ 1663∣n := by
    rcases branch with d631 | d1663
    · have h := Erdos1052C9.shrink631 up core geom ok.2 three five seven sixteen d79 d13 small d631
      exact ⟨d631,h.resolve_left pos.ne'⟩
    · have h := Erdos1052C7b.shrink1663 up core geom ok.2 five sixteen d79 d13 small d1663
      exact ⟨h.resolve_left pos.ne',d1663⟩
  exact pos.ne' (Erdos1052C11.joint_zero up core geom ok.2 seed three five seven sixteen
    d79 d13 small both.1 both.2)

/-- Among all prime divisors of n, 19 is the unique contributor whose full
unitary factor is divisible by 5. -/
theorem unique_five_supplier {n : ℕ} {S : Finset ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (core : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ok : Admissible S)
    (four : 4 ∣ padicValNat 2 n) {p : ℕ} (pm : p∈n.primeFactors) :
    5 ∣ p^n.factorization p+1 ↔ p=19 := by
  have m19 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 19),actual_nineteen up core ok four,up.2.ne'⟩
  have s19 := small_prime_simple up core ok m19 (by decide) (by decide)
  have m5 := simple_child_mem up m19 s19 (by decide : Nat.Prime 5) (by decide) (by decide)
  have s5 := small_prime_simple up core ok m5 (by decide) (by decide)
  have sq : ¬5^2∣n := fun h=>by
    have bound := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization up.2.ne').mp h
    omega
  have proper : 5∣19^n.factorization 19+1 := by rw [s19]; decide
  obtain ⟨w,_,only⟩ := ThickSource.one_factor up m5 (by decide) sq
  exact ⟨fun h=>(only p ⟨pm,h⟩).trans (only 19 ⟨m19,proper⟩).symm,fun h=>h ▸ proper⟩

#print axioms actual_nineteen
#print axioms unique_five_supplier
end ThinExtensions
