import MovingCore

/-! Uniformity over families with bounded numbers of repeated odd primes. -/
namespace UnaryPartition
open Finset

theorem uniform_iff_composite_halves (G : ℕ → Finset ℕ → Prop) (K : ℕ)
    (gives : ∀n S,G n S → Erdos1052.IsUnitaryPerfect n ∧
      (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) ∧ S.card≤K) :
    (∃A : ℕ, ∀n S,G n S → padicValNat 2 n≤A) ↔
      (∃H : ℕ, ∀n S,G n S → (compositeHalves (simple n S)).card≤H) := by
  constructor
  · rintro ⟨A,cap⟩
    refine ⟨A+1,?_⟩
    intro n S h
    have incl : compositeHalves (simple n S) ⊆ n.primeFactors.filter (fun p=>p≠2) := by
      intro p hp
      have e := mem_erase.mp (mem_sdiff.mp (mem_filter.mp hp).1).1
      exact mem_filter.mpr ⟨e.2,e.1⟩
    have raw := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le (gives n S h).1
    exact (card_le_card incl).trans (raw.trans (by have := cap n S h;omega))
  · rintro ⟨H,cap⟩
    obtain ⟨A,unif⟩ := bounded_by_composites K H
    refine ⟨A,?_⟩
    intro n S h
    obtain ⟨up,core,rank⟩ := gives n S h
    exact unif n S up core rank (cap n S h)

#print axioms uniform_iff_composite_halves
end UnaryPartition
