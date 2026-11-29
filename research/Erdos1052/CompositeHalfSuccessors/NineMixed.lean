import BranchCount
import BranchInputs
import WindowGap
import ResidualFive

/-! Five further simple non-Mersenne prime factors are required beyond
5, 19, 223 and 607. -/
namespace Repeated3967
open Finset ThickLedger

theorem upper_residual_floor {n:ℕ} {S:Finset ℕ}
    (gap:∀p:ℕ,p∈simple n S → p<30583 → p∈extended)
    (knownPure:Msmall∩pure n S={3,7,31}) :
    ∀p∈others n S \ {5,19,223,607},p=7933 ∨ p=16381 ∨ p=19423 ∨ 30583≤p := by
  intro p h
  obtain ⟨pm,notMixed⟩:=mem_sdiff.mp h
  obtain ⟨sm,notPure⟩:=mem_sdiff.mp pm
  by_contra! bad
  have listed:=gap p sm bad.2.2.2
  have noPure:p∉({3,7,31}:Finset ℕ) := fun m=>notPure ((show ({3,7,31}:Finset ℕ)⊆pure n S from knownPure ▸ inter_subset_right) m)
  have no8191:p≠8191 := by
    intro e
    subst p
    exact notPure (of_power sm (by decide : 8191+1=2^13))
  simp only [extended,below,mem_insert,mem_singleton,not_or] at listed noPure notMixed
  omega

theorem nine_mixed {n:ℕ} {S:Finset ℕ} (up:Erdos1052.IsUnitaryPerfect n)
    (hs:Core n S) (ok:ThinExtensions.Admissible S) (anchor:3967∈S)
    (seed:∃z∈S,z%3=2) (fixed:first⊆simple n S)
    (low:∀q:ℕ,q.Prime → q∣n → q<152 → q=2∨q=3∨q=5∨q=7∨q=19∨q=31)
    (absent:∀q∈({991,1213,1783}:Finset ℕ),¬q∣n) (a16:16≤padicValNat 2 n) :
    9≤(others n S).card := by
  obtain ⟨knownPure,knownMixed⟩:=fixed_parts fixed low
  have eligible:=upper_residual_floor (fun _=>upper_gap up hs ok anchor seed fixed low absent) knownPure
  have mass:=residual_abundance up hs (fun z h=>(ok.1 z h).2) ok.2 a16 knownPure knownMixed
  have count:=five_residual eligible mass
  have size:=card_sdiff_of_subset knownMixed
  rw [show ({5,19,223,607}:Finset ℕ).card=4 by decide] at size
  omega

theorem actual_branch {n:ℕ} {S:Finset ℕ} (up:Erdos1052.IsUnitaryPerfect n)
    (hs:∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (large:∀z∈S,128≤z ∧ S.card+3≤z)
    (mass:(∏z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))))≤2101/2097)
    (four:4∣padicValNat 2 n) (three:3∣n) (five:5∣n) (seven:7∣n) (nineteen:19∣n)
    (thirtyOne:31∣n)
    (low:∀q:ℕ,q.Prime → q∣n → q<152 → q=2∨q=3∨q=5∨q=7∨q=19∨q=31)
    (sixZeroSeven:607∣n) (twoTwoThree:223∣n) (no991:¬991∣n) (no1213:¬1213∣n)
    (no1783:¬1783∣n) (an:3967∣n) (even:Even (n.factorization 3967)) :
    (∀p∈simple n S,p<30583 → p∈extended) ∧ 9≤(others n S).card := by
  have ok:ThinExtensions.Admissible S:=⟨fun z m=>⟨((hs z).mp m).1,large z m⟩,mass⟩
  obtain ⟨anchor,fixed,a16⟩:=actual_inputs up hs ok three five seven nineteen thirtyOne twoTwoThree
    sixZeroSeven an even (ThinExtensions.thin_core_sixteen up hs ok four)
  obtain ⟨z,m,_,res⟩:=(ThinExtensions.automatic_extension up hs ok four S (by rfl) ok).1
  have seed : ∃z∈S,z%3=2 := ⟨z,m,res⟩
  have absent:=actual_absent no991 no1213 no1783
  exact ⟨fun _=>upper_gap up hs ok anchor seed fixed low absent,
    nine_mixed up hs ok anchor seed fixed low absent a16⟩

#print axioms nine_mixed
#print axioms actual_branch
end Repeated3967
