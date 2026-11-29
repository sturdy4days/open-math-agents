import ActualNo19
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1

/-! The first positive branch of historical #1930, after discharging its premises. -/
namespace ThinExtensions
open Finset

theorem actual_nineteen_first_support {n : ℕ} {S : Finset ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (core : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ok : Admissible S)
    (four : 4∣padicValNat 2 n) :
    31∣n ∧ (∀q : ℕ,q.Prime → q∣n → q<152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31) ∧
      (223∣n ∨ 433∣n ∨ 607∣n) := by
  have pos := unitary_padic_pos up
  have div := thin_core_sixteen up core ok four
  have large : 9<padicValNat 2 n := by omega
  obtain ⟨five,seven,_⟩ := actual_five_chain up core ok large
  have support := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.core_with_19
    up core (fun z hz=>(ok.1 z hz).2) ok.2 four five seven (actual_nineteen up core ok four)
  exact support.resolve_left (by omega)

theorem actual_thirty_one {n : ℕ} {S : Finset ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (core : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ok : Admissible S)
    (four : 4∣padicValNat 2 n) : 31∣n :=
  (actual_nineteen_first_support up core ok four).1

#print axioms actual_nineteen_first_support
#print axioms actual_thirty_one
end ThinExtensions
