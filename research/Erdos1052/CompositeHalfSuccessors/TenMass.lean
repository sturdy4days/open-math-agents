import TenMixed
import TerminalProductCap

/-! A uniform positive reciprocal mass remains after deleting any five of the
additional non-Mersenne simple prime divisors. -/
namespace Repeated3967
open Finset ThickLedger

theorem after_five {X W:Finset ℕ} (eligible:∀p∈X,p=7933 ∨ p=16381 ∨ p=19423 ∨ 30583≤p)
    (mass : (2:ℚ)≤((131073/131072)*(4403701/4403700)*(8192/8191)*(98304/98303))*(8388608/4196191)*gain X)
    (ws:W⊆X) (size:W.card≤5) : 1/200001 < ∑p∈X \ W,1/(p:ℚ) := by
  have margin:=five_residual_margin (fun p h=>eligible p (ws h)) size
  have rem:=prod_sdiff (f:=ratRate) ws
  change gain (X \ W)*gain W=gain X at rem
  have floor : 200001/200000<gain (X \ W) := by
    by_contra! low
    have cap:=mul_le_mul_of_nonneg_right low (show 0≤gain W from prod_nonneg (fun _ _=>by unfold ratRate; positivity))
    rw [rem] at cap
    linarith only [mass,margin,cap]
  by_contra! low
  have bound:=ThreeTail.prod_one_add_le_reciprocal (X \ W) (fun p=>1/(p:ℚ))
    (fun _ _=>by positivity) (by linarith)
  change gain (X \ W)≤_ at bound
  apply floor.not_ge (bound.trans ?_)
  apply (div_le_iff₀ (by linarith)).mpr
  linarith

theorem actual_mass_after_five {n:ℕ} {S:Finset ℕ} (up:Erdos1052.IsUnitaryPerfect n)
    (hs:Core n S) (ok:ThinExtensions.Admissible S) (anchor:3967∈S)
    (seed:∃z∈S,z%3=2) (fixed:first⊆simple n S)
    (low:∀q:ℕ,q.Prime → q∣n → q<152 → q=2∨q=3∨q=5∨q=7∨q=19∨q=31)
    (absent:∀q∈({991,1213,1783}:Finset ℕ),¬q∣n) (a16:16≤padicValNat 2 n)
    (W:Finset ℕ) (ws:W⊆others n S \ {5,19,223,607}) (size:W.card≤5) :
    1/200001 < ∑p∈(others n S \ {5,19,223,607}) \ W,1/(p:ℚ) := by
  obtain ⟨knownPure,knownMixed⟩:=fixed_parts fixed low
  have eligible:=upper_residual_floor (fun _=>upper_gap up hs ok anchor seed fixed low absent) knownPure
  have count:=nine_mixed up hs ok anchor seed fixed low absent a16
  have a17:=binary_floor up hs knownPure count
  have mass:=refined_mass up hs ok a17 knownPure knownMixed
  exact after_five eligible mass ws size

#print axioms actual_mass_after_five
end Repeated3967
