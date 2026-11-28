import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1
import ParentChoice

/-! The registered product model supplies the unique-parent condition for odd components. -/

namespace SmoothForest

/-- Specialize the published no-collision theorem to the sole repeated odd prime 3.
The conclusion holds for all simple components, including any selected residual subset. -/
theorem parent_unique_three {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1) * (1+3^e) * ∏ p ∈ P, (p+1) = 2^(m+1) * 3^e * ∏ p ∈ P, p) :
    ∀ q : ℕ, q.Prime → 5 ≤ q → ∀ p ∈ P, ∀ p' ∈ P, q ∣ p+1 → q ∣ p'+1 → p=p' := by
  have only_three : ∀ c : ℕ, c.Prime → c ∣ 3^e → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp
      (hc.dvd_of_dvd_pow hd))
  have unique := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts hP only_three E).2.2.1
  intro q hq hq5
  exact unique q hq (by omega) (fun h => by have := Finset.mem_singleton.mp h; omega)

/-- The residual nonleaves at e=19 can select residual children injectively. -/
theorem e19_select_children {m : ℕ} {P R Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1) * (1+3^19) * ∏ p ∈ P, (p+1) = 2^(m+1) * 3^19 * ∏ p ∈ P, p)
    (hR : R ⊆ P) (hchild : ∀ p ∈ R, ∃ q ∈ Q, q.Prime ∧ 5 ≤ q ∧ q ∣ p+1) :
    ∃ f : R → Q, Function.Injective f ∧ ∀ p : R, (f p : ℕ) ∣ (p : ℕ)+1 :=
  select_children hR hchild (parent_unique_three hP E)

end SmoothForest
