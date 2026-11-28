import BoundComposition
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-! Compose the four divisibility alternatives into the registered parent H1. -/
namespace ElevenSplit

theorem registered_h1_eq : ParentH1 = OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := rfl

theorem registered_split_bound (two_of_three : ∀ n : ℕ, Eligible n → TwoOfThree n)
    (missing19 : Missing19) (missing23 : Missing23)
    (missing31 : Missing31) (allThree : AllThree) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 :=
  split_bound two_of_three missing19 missing23 missing31 allThree

end ElevenSplit
