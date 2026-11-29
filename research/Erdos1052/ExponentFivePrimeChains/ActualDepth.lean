import ActualResidues
import DeepResidues

/-! A single residue class suffices to control the full mixed-prime count
throughout the repeated-three exponent-five unitary-perfect family. -/
namespace FiveCount

theorem deep_class (p : ℕ) : p%96=31 ↔ p%3=1 ∧ 32∣p+1 := by omega

theorem actual_mod96 {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (u : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (five : n.factorization 3=5) :
    ((n.primeFactors.erase 3).filter counted).card +
      36*((2^(padicValNat 2 n)+1).factorization 3) ≤
      19*((n.primeFactors.erase 3).filter (fun p=>p%96=31)).card + 207 :=
  (actual_three_residues unit u five).trans
    (Nat.add_le_add_right (FiniteMasks.exceptional_packing (n.primeFactors.erase 3)) 207)

#print axioms actual_mod96
end FiveCount
