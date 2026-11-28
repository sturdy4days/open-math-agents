import DonorRows00
import DonorRows01
import DonorRows04
import DonorRows05
import DonorRows06
import DonorRows07
import DonorRows08
import DonorRows10
import DonorRows12
import DonorRows13
import DonorRows14
import DonorRows15
import DonorRows16
import DonorRows17
import DonorRows18
import DonorRows19
import DonorRows20
import DonorRows21
import DonorRows22
import DonorRows23

/-! Twenty forbidden prime divisors of the binary exponent across all three one-donor cases. -/
namespace DonorTrace

def common : Finset ℕ := {67, 163, 233, 331, 409, 1453, 1567, 1721, 1831, 2089, 2099, 2347, 2683, 2729, 2791, 2917, 3187, 3313, 3847, 4133}

theorem excludes_common {a q : ℕ}
    (cases : (q=5 ∧ ∃ m, Odd m ∧ a=2*m) ∨ (q=17 ∧ ∃ m, Odd m ∧ a=4*m) ∨ (q=257 ∧ ∃ m, Odd m ∧ a=8*m))
    (one : ∀ p, p.Prime → p%3=2 → p ∣ 2^a+1 → p=q) :
    ∀ ℓ ∈ common, ¬ℓ ∣ a := by
  intro ℓ listed
  simp only [common, Finset.mem_insert, Finset.mem_singleton] at listed
  rcases cases with ⟨rfl,shape⟩ | ⟨rfl,shape⟩ | ⟨rfl,shape⟩
  · rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact excludes row_5_67 shape one
    · exact excludes row_5_163 shape one
    · exact excludes row_5_233 shape one
    · exact excludes row_5_331 shape one
    · exact excludes row_5_409 shape one
    · exact excludes row_5_1453 shape one
    · exact excludes row_5_1567 shape one
    · exact excludes row_5_1721 shape one
    · exact excludes row_5_1831 shape one
    · exact excludes row_5_2089 shape one
    · exact excludes row_5_2099 shape one
    · exact excludes row_5_2347 shape one
    · exact excludes row_5_2683 shape one
    · exact excludes row_5_2729 shape one
    · exact excludes row_5_2791 shape one
    · exact excludes row_5_2917 shape one
    · exact excludes row_5_3187 shape one
    · exact excludes row_5_3313 shape one
    · exact excludes row_5_3847 shape one
    · exact excludes row_5_4133 shape one
  · rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact excludes row_17_67 shape one
    · exact excludes row_17_163 shape one
    · exact excludes row_17_233 shape one
    · exact excludes row_17_331 shape one
    · exact excludes row_17_409 shape one
    · exact excludes row_17_1453 shape one
    · exact excludes row_17_1567 shape one
    · exact excludes row_17_1721 shape one
    · exact excludes row_17_1831 shape one
    · exact excludes row_17_2089 shape one
    · exact excludes row_17_2099 shape one
    · exact excludes row_17_2347 shape one
    · exact excludes row_17_2683 shape one
    · exact excludes row_17_2729 shape one
    · exact excludes row_17_2791 shape one
    · exact excludes row_17_2917 shape one
    · exact excludes row_17_3187 shape one
    · exact excludes row_17_3313 shape one
    · exact excludes row_17_3847 shape one
    · exact excludes row_17_4133 shape one
  · rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact excludes row_257_67 shape one
    · exact excludes row_257_163 shape one
    · exact excludes row_257_233 shape one
    · exact excludes row_257_331 shape one
    · exact excludes row_257_409 shape one
    · exact excludes row_257_1453 shape one
    · exact excludes row_257_1567 shape one
    · exact excludes row_257_1721 shape one
    · exact excludes row_257_1831 shape one
    · exact excludes row_257_2089 shape one
    · exact excludes row_257_2099 shape one
    · exact excludes row_257_2347 shape one
    · exact excludes row_257_2683 shape one
    · exact excludes row_257_2729 shape one
    · exact excludes row_257_2791 shape one
    · exact excludes row_257_2917 shape one
    · exact excludes row_257_3187 shape one
    · exact excludes row_257_3313 shape one
    · exact excludes row_257_3847 shape one
    · exact excludes row_257_4133 shape one

#print axioms excludes_common
end DonorTrace
