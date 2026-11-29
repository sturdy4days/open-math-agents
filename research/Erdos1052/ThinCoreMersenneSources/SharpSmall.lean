import SmallA

/-! An explicit witness for the sharp uniform no-19 count on all admissible cores. -/
namespace ThinExtensions
open Finset

theorem two_at_87360 :
    Erdos1052.IsUnitaryPerfect 87360 ∧ ¬19∣87360 ∧ Admissible ∅ ∧
      (∀p, p∈(∅ : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣87360) ∧
      ((((87360:ℕ).primeFactors.erase 2) \ ∅).filter
        (fun p=>p+1=2^(p+1).factorization 2)).card=2 := by
  have factors : (87360:ℕ).primeFactors={2,3,5,7,13} := by decide +kernel
  have val : (∏p∈(87360:ℕ).primeFactors,(1+p^((87360:ℕ).factorization p)))=2*87360 := by
    rw [factors]
    decide +kernel
  have total := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod (n:=87360) (by decide)
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_sum_proper_add (by decide),val] at total
  refine ⟨⟨Nat.add_right_cancel (show _+87360=87360+87360 from total),by decide⟩,by decide,⟨by simp,by norm_num [score]⟩,?_,?_⟩
  · intro p
    simp only [notMem_empty, false_iff,not_and]
    intro pr odd d
    have m := Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans d,by decide⟩
    rw [factors] at m
    simp only [mem_insert,mem_singleton] at m
    rcases m with h|h|h|h|h <;> subst p <;> first | exact odd rfl | exact absurd d (by decide)
  · rw [factors]
    decide +kernel

#print axioms two_at_87360
end ThinExtensions
