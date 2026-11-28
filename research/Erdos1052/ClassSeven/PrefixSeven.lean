import PrefixCover
import PrefixTransfer
import PrefixForks
import ClosedPrefix

/-! For any fixed odd core and any requested count, every sufficiently large completion
already contains that many primes seven modulo twenty-four drawn from a fixed finite prefix. -/
namespace ClassSeven
open Finset FixedCore

theorem prefix_exception_bound {c a h : ℕ} {S D : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (bal : Balanced c a S) (pr : ∀ p∈S,p.Prime ∧ ¬p∣2^a*c)
    (sub : D ⊆ S) (closed : ∀ s∈D, ∀ q∈S, q∣1+s → q∈D)
    (h7 : (D.filter (fun s => s%24=7)).card≤h) :
    (exceptionalFinset D).card ≤ exceptionBudget c h := by
  apply cover_prefix_exceptions ha hc bal pr sub closed h7
  · exact fun _ => TerminalBudget.prefix_seven_terminals ha hc bal pr sub closed h7
  · exact fun _ => TerminalBudget.prefix_seven_forks ha hc bal pr sub closed h7

theorem uniform_seven_prefix {c : ℕ} (hc : Odd c) (h : ℕ) :
    ∃ N : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, N<a →
      (∀ p∈S,p.Prime ∧ ¬p∣2^a*c) → Balanced c a S →
      h < (S.filter (fun p => p≤N ∧ p%24=7)).card := by
  obtain ⟨N,bound⟩ := uniform_exception_prefix hc (exceptionBudget c h)
  refine ⟨N,?_⟩
  intro a S large pr bal
  have beyond := bound a S large.le pr bal
  by_contra! few
  let D := S.filter (·≤N)
  have eq : D.filter (fun p => p%24=7)=S.filter (fun p => p≤N ∧ p%24=7) := by
    ext p; simp [D,and_assoc]
  have small : (D.filter (fun p => p%24=7)).card≤h := by rwa [eq]
  exact (not_lt_of_ge (prefix_exception_bound (by omega : 0<a) hc bal pr (filter_subset ..)
    (closed_size_prefix (by omega : 0<a) pr) small)) beyond

/-- The forced finite list of primes can be placed entirely above any prescribed lower bound. -/
theorem uniform_seven_interval {c : ℕ} (hc : Odd c) (h L : ℕ) :
    ∃ N : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, N<a →
      (∀ p∈S,p.Prime ∧ ¬p∣2^a*c) → Balanced c a S →
      h < (S.filter (fun p => L<p ∧ p≤N ∧ p%24=7)).card := by
  obtain ⟨N,bound⟩ := uniform_seven_prefix hc (h+L+1)
  refine ⟨N,?_⟩
  intro a S large pr bal
  let W := S.filter (fun p => p≤N ∧ p%24=7)
  have full : h+L+1 < W.card := bound a S large pr bal
  let T := S.filter (fun p => L<p ∧ p≤N ∧ p%24=7)
  have split : W ⊆ range (L+1) ∪ T := by
    intro p hp
    by_cases above : L<p
    · obtain ⟨mem,lo,seven⟩ := mem_filter.mp hp
      exact mem_union_right _ (mem_filter.mpr ⟨mem,above,lo,seven⟩)
    · exact mem_union_left _ (mem_range.mpr (by omega))
  have size := (card_le_card split).trans (card_union_le _ _)
  rw [card_range] at size
  change h < T.card
  omega

#print axioms uniform_seven_prefix
#print axioms uniform_seven_interval
end ClassSeven
