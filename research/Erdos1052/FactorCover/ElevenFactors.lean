import CapSound
import FiveDivides
import PricesEleven
import PricesNineteenTwentyThree
import PricesNineteenThirtyOne
import PricesTwentyThreeThirtyOne

/-! Actual factor divisibilities and the two-out-of-three cover at exponent eleven. -/
namespace ElevenForest
open Finset
open scoped Classical

theorem factor11 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2∣n ↔ p=3) (e : n.factorization 3=11) :
    11∣n := by
  have no := caseEleven.table_excludes [11] hn rep e (by decide +kernel)
    (by norm_num [caseEleven]) (by norm_num [caseEleven,plain]) caseEleven_edge caseEleven_leaf caseEleven_cost
  by_contra bad
  apply no
  intro r hr
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
  subst r
  exact bad

theorem factor19Or23 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2∣n ↔ p=3) (e : n.factorization 3=11) :
    19∣n ∨ 23∣n := by
  have no := caseNineteenTwentyThree.table_excludes [19, 23] hn rep e (by decide +kernel)
    (by norm_num [caseNineteenTwentyThree]) (by norm_num [caseNineteenTwentyThree,plain]) caseNineteenTwentyThree_edge caseNineteenTwentyThree_leaf caseNineteenTwentyThree_cost
  by_contra bad
  apply no
  intro r hr
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl|rfl <;> tauto

theorem factor19Or31 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2∣n ↔ p=3) (e : n.factorization 3=11) :
    19∣n ∨ 31∣n := by
  have no := caseNineteenThirtyOne.table_excludes [19, 31] hn rep e (by decide +kernel)
    (by norm_num [caseNineteenThirtyOne]) (by norm_num [caseNineteenThirtyOne,plain]) caseNineteenThirtyOne_edge caseNineteenThirtyOne_leaf caseNineteenThirtyOne_cost
  by_contra bad
  apply no
  intro r hr
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl|rfl <;> tauto

theorem factor23Or31 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2∣n ↔ p=3) (e : n.factorization 3=11) :
    23∣n ∨ 31∣n := by
  have no := caseTwentyThreeThirtyOne.table_excludes [23, 31] hn rep e (by decide +kernel)
    (by norm_num [caseTwentyThreeThirtyOne]) (by norm_num [caseTwentyThreeThirtyOne,plain]) caseTwentyThreeThirtyOne_edge caseTwentyThreeThirtyOne_leaf caseTwentyThreeThirtyOne_cost
  by_contra bad
  apply no
  intro r hr
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl|rfl <;> tauto

theorem exponent_eleven_factors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2∣n ↔ p=3) (e : n.factorization 3=11) :
    5∣n ∧ 11∣n ∧ ((19∣n ∧ 23∣n) ∨ (19∣n ∧ 31∣n) ∨ (23∣n ∧ 31∣n)) := by
  refine ⟨five_dvd hn rep e,factor11 hn rep e,?_⟩
  have a := factor19Or23 hn rep e
  have b := factor19Or31 hn rep e
  have c := factor23Or31 hn rep e
  tauto

#print axioms five_dvd
#print axioms CapTable.table_excludes
#print axioms exponent_eleven_factors
end ElevenForest
