import NineMixed
import TailSeventeen
import ResidualSix

/-! The compulsory support leaves six further simple non-Mersenne primes
once the exponent-thirteen Mersenne factor is treated exactly. -/
namespace Repeated3967
open Finset ThickLedger

theorem refined_mass {n : ℕ} {S : Finset ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (hs:Core n S) (ok:ThinExtensions.Admissible S) (a17:17≤padicValNat 2 n)
    (kp:Msmall∩pure n S={3,7,31}) (km:({5,19,223,607}:Finset ℕ)⊆others n S) :
    (2:ℚ)≤((131073/131072)*(4403701/4403700)*(8192/8191)*(98304/98303))*
      (8388608/4196191)*gain (others n S \ {5,19,223,607}) := by
  have nonneg (V:Finset ℕ) : 0≤gain V := prod_nonneg (fun _ _=>by unfold ratRate;positivity)
  have sub:({3,7,31}:Finset ℕ)⊆pure n S := kp ▸ inter_subset_right
  have eq : pure n S \ {3,7,31}=pure n S \ Msmall := by rw [←kp];ext p;simp
  have first:=prod_sdiff (f:=ratRate) sub
  change gain (pure n S \ {3,7,31})*gain {3,7,31}=gain (pure n S) at first
  rw [eq] at first
  have second:=prod_sdiff (f:=ratRate) km
  change gain (others n S \ {5,19,223,607})*gain {5,19,223,607}=gain (others n S) at second
  have tail:gain (pure n S)≤((8192/8191:ℚ)*(98304/98303))*gain {3,7,31}:=by
    rw [←first]
    exact mul_le_mul_of_nonneg_right pure_tail_seventeen (nonneg _)
  have fixed : gain {3,7,31}*gain {5,19,223,607}=(8388608/4196191:ℚ) := by
    norm_num [gain,ratRate,prod_insert]
  have power : (131072:ℚ)≤2^(padicValNat 2 n) :=
    calc _ = (2:ℚ)^17 := by norm_num
         _ ≤ _ := pow_le_pow_right₀ (by norm_num) a17
  have bin : 1+1/(2:ℚ)^(padicValNat 2 n)≤131073/131072 := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<131072) power]
  have full:=sharp_abundance up hs (fun z m=>(ok.1 z m).2) ok.2 (by omega)
  change 2≤(1+1/(2:ℚ)^(padicValNat 2 n))*(1+1/4403700)*gain (pure n S)*gain (others n S) at full
  have scalar:=mul_le_mul_of_nonneg_right bin (by norm_num : (0:ℚ)≤1+1/4403700)
  have combined:=mul_le_mul scalar tail (nonneg _) (by norm_num)
  have bound:=full.trans (mul_le_mul_of_nonneg_right combined (nonneg _))
  rw [←second] at bound
  rw [←fixed]
  calc (2:ℚ)≤_ := bound
       _=_ := by ring

theorem binary_floor {n:ℕ} {S:Finset ℕ} (up:Erdos1052.IsUnitaryPerfect n)
    (hs:Core n S)
    (kp:Msmall∩pure n S={3,7,31}) (c9:9≤(others n S).card) : 17≤padicValNat 2 n := by
  have sub:({2,3,5}:Finset ℕ)⊆exps n S := by
    intro e m
    let p:=2^e-1
    have table : ∀r∈({2,3,5}:Finset ℕ),(2^r-1)∈({3,7,31}:Finset ℕ) := by decide
    have mem:p∈pure n S := (show ({3,7,31}:Finset ℕ)⊆pure n S from kp ▸ inter_subset_right) (table e m)
    have power:p+1=2^e := Nat.sub_add_cancel (Nat.pow_pos (by decide))
    apply mem_image.mpr
    refine ⟨p,mem,?_⟩
    unfold width
    rw [power,Nat.prime_two.factorization_pow,Finsupp.single_eq_same]
  have sum:=sum_le_sum_of_subset (f:=fun e:ℕ=>e) sub
  rw [show (∑e∈({2,3,5}:Finset ℕ),e)=10 by decide] at sum
  have budget:=exp_budget up hs
  clear * - sum budget c9
  omega

theorem ten_mixed {n:ℕ} {S:Finset ℕ} (up:Erdos1052.IsUnitaryPerfect n)
    (hs:Core n S) (ok:ThinExtensions.Admissible S) (anchor:3967∈S)
    (seed:∃z∈S,z%3=2) (fixed:first⊆simple n S)
    (low:∀q:ℕ,q.Prime → q∣n → q<152 → q=2∨q=3∨q=5∨q=7∨q=19∨q=31)
    (absent:∀q∈({991,1213,1783}:Finset ℕ),¬q∣n) (a16:16≤padicValNat 2 n) :
    10≤(others n S).card := by
  obtain ⟨kp,km⟩:=fixed_parts fixed low
  have eligible:=upper_residual_floor (fun _=>upper_gap up hs ok anchor seed fixed low absent) kp
  have c9:=nine_mixed up hs ok anchor seed fixed low absent a16
  have a17:=binary_floor up hs kp c9
  have mass:=refined_mass up hs ok a17 kp km
  have count:=six_residual eligible mass
  have size:=card_sdiff_of_subset km
  rw [show ({5,19,223,607}:Finset ℕ).card=4 by decide] at size
  omega

theorem actual_ten_mixed {n:ℕ} {S:Finset ℕ} (up:Erdos1052.IsUnitaryPerfect n)
    (hs:∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (large:∀z∈S,128≤z ∧ S.card+3≤z)
    (mass:(∏z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))))≤2101/2097)
    (four:4∣padicValNat 2 n) (three:3∣n) (five:5∣n) (seven:7∣n) (nineteen:19∣n)
    (thirtyOne:31∣n)
    (low:∀q:ℕ,q.Prime → q∣n → q<152 → q=2∨q=3∨q=5∨q=7∨q=19∨q=31)
    (sixZeroSeven:607∣n) (twoTwoThree:223∣n) (no991:¬991∣n) (no1213:¬1213∣n)
    (no1783:¬1783∣n) (an:3967∣n) (even:Even (n.factorization 3967)) :
    10≤(others n S).card := by
  have ok:ThinExtensions.Admissible S:=⟨fun z m=>⟨((hs z).mp m).1,large z m⟩,mass⟩
  obtain ⟨anchor,fixed,a16⟩:=actual_inputs up hs ok three five seven nineteen thirtyOne twoTwoThree
    sixZeroSeven an even (ThinExtensions.thin_core_sixteen up hs ok four)
  obtain ⟨z,m,_,res⟩:=(ThinExtensions.automatic_extension up hs ok four S (by rfl) ok).1
  exact ten_mixed up hs ok anchor ⟨z,m,res⟩ fixed low (actual_absent no991 no1213 no1783) a16

#print axioms actual_ten_mixed
end Repeated3967
