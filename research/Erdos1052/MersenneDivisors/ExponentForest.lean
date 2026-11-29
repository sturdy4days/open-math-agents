import MersenneForest
import OddSeedGrowth
import SeedMultiplicity

/-! The odd-factor multiplicity of the binary exponent and the branch excess
share one budget measured by the Mersenne primes of n. -/
namespace MersenneForest
open ArithmeticFunction

private theorem vtwo_pos {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) : 0<n.factorization 2 :=
  Nat.prime_two.factorization_pos_of_dvd hu.2.ne'
    (Nat.dvd_of_mem_primeFactors (MersenneOwner.two_mem hu))

theorem seed_factor_budget {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (sole : CorePath243.Sole n)
    (e : n.factorization 3=5) :
    cardFactors (2^(n.factorization 2)+1)+E n≤M n+3 := by
  have b := (two_sided hu sole e).2
  rw [MersenneOwner.binary_multiplicity hu sole]
  omega

/-- Includes the multiplicity of the complete Fermat factor 2^(2^v)+1. -/
theorem fermat_budget {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (sole : CorePath243.Sole n)
    (e : n.factorization 3=5) :
    let a := n.factorization 2
    cardFactors (ordCompl[2] a)+cardFactors (2^(2^(a.factorization 2))+1)+E n≤M n+3 := by
  have grow := OddSeedGrowth.dyadic_base (vtwo_pos hu)
  have b := seed_factor_budget hu sole e
  dsimp only
  omega

theorem odd_exponent_budget {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (sole : CorePath243.Sole n) (e : n.factorization 3=5) :
    cardFactors (ordCompl[2] (n.factorization 2))+E n≤M n+2 := by
  have grow := OddSeedGrowth.exponent_omega (vtwo_pos hu)
  have b := seed_factor_budget hu sole e
  omega

#print axioms seed_factor_budget
#print axioms fermat_budget
#print axioms odd_exponent_budget
end MersenneForest
