import ActualFiveMixed
import ThickFinite

/-! The compulsory first support excludes exponent seven from the table below
107. This removes 100 units from the finite-table correction. -/
namespace ThickLedger
open Finset

set_option maxHeartbeats 2000000 in
theorem actual_exponent_cutoff {n : ℕ} {S : Finset ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (hs : Core n S) (large : ∀z∈S,128≤z ∧ S.card+3≤z)
    (mass : (∏z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097)
    (four : 4∣padicValNat 2 n) :
    107*(pure n S).card+S.card ≤ padicValNat 2 n+718 := by
  have ok : ThinExtensions.Admissible S :=
    ⟨fun z h=>⟨((hs z).mp h).1,large z h⟩,mass⟩
  have support := (ThinExtensions.actual_nineteen_first_support up hs ok four).2.1
  have missing : 7∉exps n S := by
    rintro mem
    obtain ⟨p,h,e⟩:=mem_image.mp mem
    have pow := (mem_filter.mp h).2
    rw [e] at pow
    norm_num at pow
    have pe : p=127 := by omega
    subst p
    have member := (mem_erase.mp (mem_sdiff.mp (mem_filter.mp h).1).1).2
    have bad := support 127 (by decide) (Nat.dvd_of_mem_primeFactors member) (by decide)
    omega
  have nineteenth := ThinExtensions.actual_nineteen up hs ok four
  have p19 : 19∈others n S := by
    have s19 : 19∈simple n S := mem_sdiff.mpr ⟨mem_erase.mpr ⟨by decide,
      Nat.mem_primeFactors.mpr ⟨by decide,nineteenth,up.2.ne'⟩⟩,
      fun m=>(by have := (large 19 m).1;omega : False)⟩
    refine mem_sdiff.mpr ⟨s19,?_⟩
    intro h
    have eq := (mem_filter.mp h).2
    have five : 5∣2^(width 19) := eq ▸ (by decide : 5∣19+1)
    exact (by decide : ¬(5:ℕ)∣2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow five)
  let E:=exps n S
  have pt (e:ℕ) (_:e∈E) : 107≤e+(if e<107 then 107-e else 0) := by split_ifs <;> omega
  have lim:=sum_le_sum pt
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,←sum_filter] at lim
  have sub : E.filter (fun e=>e<107)⊆SmallExponentTable.small.erase 7 := by
    intro e he
    obtain ⟨mem,small⟩:=mem_filter.mp he
    exact mem_erase.mpr ⟨fun eq=>missing (eq ▸ mem),
      SmallExponentTable.below_107 small (admissible mem)⟩
  have deficits := sum_le_sum_of_subset (f:=fun e=>107-e) sub
  have penalty : (∑e∈SmallExponentTable.small.erase 7,(107-e))=723 := by decide
  rw [penalty] at deficits
  have cur:=nineteen_width_budget up hs p19
  change (∑e∈E,e)+_+_≤_ at cur
  have size:E.card=(pure n S).card:=exp_card n S
  have count:=(actual_five_mixed up hs large mass four).1
  simp only [Nat.cast_id] at lim
  omega

#print axioms actual_exponent_cutoff
end ThickLedger
