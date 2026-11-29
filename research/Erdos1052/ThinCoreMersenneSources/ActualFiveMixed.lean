import FiveMixed
import ActualThirtyOne
import BinaryExcess

/-! In the registered repeated-prime regime, at least five of the simple odd
prime divisors are non-Mersenne. The shift of the compulsory divisor 5 also
supplies 3, so the separate hypothesis on 3 is unnecessary. -/
namespace ThickLedger
open Finset

set_option maxHeartbeats 2000000 in
theorem actual_five_mixed {n:ℕ} {S:Finset ℕ} (up:Erdos1052.IsUnitaryPerfect n)
    (hs:Core n S) (large:∀z∈S,128≤z ∧ S.card+3≤z)
    (mass : (∏z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097)
    (four:4∣padicValNat 2 n) :
    5≤(others n S).card ∧ (pure n S).card^2+S.card+6≤padicValNat 2 n ∧
      (∑e∈(exps n S).erase 2,e)+S.card+7≤padicValNat 2 n := by
  have ok : ThinExtensions.Admissible S :=
    ⟨fun z h=>⟨((hs z).mp h).1,large z h⟩,mass⟩
  have sixteen := ThinExtensions.thin_core_sixteen up hs ok four
  have pos := ThinExtensions.unitary_padic_pos up
  have a16 : 16≤padicValNat 2 n := Nat.le_of_dvd pos sixteen
  obtain ⟨five,seven,_⟩ := ThinExtensions.actual_five_chain up hs ok (lt_of_lt_of_le (by decide : 9<16) a16)
  have nineteen := ThinExtensions.actual_nineteen up hs ok four
  have thirtyOne := ThinExtensions.actual_thirty_one up hs ok four
  have fiveMem := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5),five,up.2.ne'⟩
  have fiveSimple := ThickSource.outside_simple up hs fiveMem (by decide)
    (fun m=>Nat.not_le_of_lt (by decide : 5<128) (large 5 m).1)
  have threeMem := ThickSource.simple_shift_mem up fiveMem fiveSimple Nat.prime_three (by decide) (by decide)
  have three := Nat.dvd_of_mem_primeFactors threeMem
  have forced (r) (hr:r∈({3,5,7,19,31}:Finset ℕ)) : r∈n.primeFactors := by
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl
    · exact threeMem
    · exact fiveMem
    · exact Nat.mem_primeFactors.mpr ⟨by decide,seven,up.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨by decide,nineteen,up.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨by decide,thirtyOne,up.2.ne'⟩
  obtain ⟨basep,basec⟩ := low_from_factors large forced
  have count := five_of_forced up hs large mass three a16 basep basec
  have out : 3∉S := fun h=>Nat.not_le_of_lt (by decide : 3<128) (large 3 h).1
  have p19 : 19∈others n S := basec (by decide : 19∈lowOther)
  obtain ⟨square,odd⟩ := nineteen_square_odd up hs three out p19
  clear * - count square odd
  omega

#print axioms actual_five_mixed
end ThickLedger
