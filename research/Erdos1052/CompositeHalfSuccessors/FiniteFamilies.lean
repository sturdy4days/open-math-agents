import UniformEquivalence

/-! Finiteness for boundedly many repeated and composite-half support primes,
using the registered fixed-prime-count theorem of Subbarao and Warren. -/
namespace UnaryPartition
open Finset

theorem finite_composite_families (K H : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ ∃S : Finset ℕ,
      (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) ∧ S.card≤K ∧
      (compositeHalves (simple n S)).card≤H}.Finite := by
  obtain ⟨B,bb⟩ := bounded_by_composites K H
  refine ((Set.finite_Iic (B+2)).biUnion (fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k)).subset ?_
  rintro n ⟨up,S,core,card,comp⟩
  have a := bb n S up core card comp
  have pf := OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le up
  exact Set.mem_iUnion₂.mpr ⟨n.primeFactors.card,show n.primeFactors.card≤B+2 by omega,up,rfl⟩

#print axioms finite_composite_families
end UnaryPartition
