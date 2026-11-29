import Completion

/-! The exact arithmetic slice of reduction 6792 has finitely many exponents
if and only if its witnesses have a uniform bound on simple primes with
composite half-shift. The bound on this count remains an open condition. -/
namespace FixedComposite
open Finset

def Witness (a c : ℕ) (S : Finset ℕ) : Prop :=
  let b:=2^a*c
  4≤S.card ∧ S⊆Icc 3 (sigma b) ∧ (∀p∈S,p.Prime ∧ ¬p∣b) ∧
  sigma b * (∏p∈S,(1+p)) = (2*b)*(∏p∈S,p)

def admissible (c : ℕ) : Set ℕ := {a | 5≤a ∧ ∃S, Witness a c S}

def halfCount (S : Finset ℕ) : ℕ := (S.filter (fun p=>¬((p+1)/2).Prime)).card
def capped (c : ℕ) : Prop := ∃H:ℕ, ∀a S, 5≤a → Witness a c S → halfCount S≤H

theorem finite_iff_capped {c : ℕ} (odd : Odd c)
    (powerful : ∀p∈c.primeFactors,2≤c.factorization p) :
    (admissible c).Finite ↔ capped c := by
  classical
  constructor
  · intro finite
    obtain ⟨M,cap⟩:=finite.bddAbove
    refine ⟨M+1,?_⟩
    intro a S h5 hs
    have ba:a≤M:=cap (show a∈admissible c from ⟨h5,S,hs⟩)
    obtain ⟨_,_,pr,bal⟩:=hs
    obtain ⟨up,val,_,support⟩:=recover (by omega : 0<a) odd powerful pr bal
    have sub : S.filter (fun p=>¬((p+1)/2).Prime) ⊆
        (completion a c S).primeFactors.filter (fun p=>p≠2) := by
      intro p hp
      have pm:= (mem_filter.mp hp).1
      rw [←support] at pm
      obtain ⟨neq,fact⟩:=mem_erase.mp (mem_sdiff.mp pm).1
      exact mem_filter.mpr ⟨fact,neq⟩
    have ncap:=OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le up
    rw [val] at ncap
    exact (card_le_card sub).trans (ncap.trans (by omega))
  · rintro ⟨H,hH⟩
    obtain ⟨M,hm⟩:=UnaryPartition.bounded_by_composites c.primeFactors.card H
    refine (Set.finite_Iic M).subset ?_
    rintro a ⟨h5,S,hS⟩
    have cap:=hH a S h5 hS
    obtain ⟨_,_,pr,bal⟩:=hS
    obtain ⟨up,val,core,support⟩:=recover (by omega : 0<a) odd powerful pr bal
    have ub:=hm (completion a c S) c.primeFactors up core le_rfl
      (show (UnaryPartition.compositeHalves (UnaryPartition.simple _ _)).card≤H by rw [support];exact cap)
    simpa only [Set.mem_Iic,val] using ub

theorem registered_iff :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1.H3 ↔
    ∀ c:ℕ, Odd c → (∀ p∈c.primeFactors,2≤c.factorization p) →
      2≤c.primeFactors.card → capped c := by
  change (∀ c:ℕ, Odd c → (∀ p∈c.primeFactors,2≤c.factorization p) →
    2≤c.primeFactors.card → (admissible c).Finite) ↔ _
  constructor
  · intro h c odd pow many
    exact (finite_iff_capped odd pow).mp (h c odd pow many)
  · intro h c odd pow many
    exact (finite_iff_capped odd pow).mpr (h c odd pow many)

#print axioms finite_iff_capped
#print axioms registered_iff
end FixedComposite
