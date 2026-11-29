import ExactAverage
import SparseGood
import CrossTransfer

/-! An implication between the two precise Chowla statements in Formal Conjectures. -/
namespace CorrelationTransfer
open Filter Finset
open scoped Topology

theorem uniform_of_iterated :
    (type_of% @ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point) →
      type_of% @ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform := by
  intro weak H grows _
  have small : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ n in atTop, average liou liou n k < ε := by
    intro ε pos
    filter_upwards [weak ε pos] with k fk
    filter_upwards [fk] with n hn
    rw [← literal]
    exact hn
  have done := cross_uniform liou (fun _ => liou) bounded_liou (fun _ => bounded_liou)
    (GrowingWindows.sparse_of_iterated _ small) H grows
  simpa only [←literal, liou] using done

#print axioms uniform_of_iterated
end CorrelationTransfer
