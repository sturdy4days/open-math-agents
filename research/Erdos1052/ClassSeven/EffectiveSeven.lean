import EffectiveExceptions
import PrefixSeven

/-! Explicit exponent and prime cutoffs forcing members of the class seven
modulo twenty-four in a balanced completion with prescribed odd core. -/
namespace ClassSeven
open Finset FixedCore

def sevenRadius (c h : ℕ) : ℕ := exceptionRadius c (exceptionBudget c h+1)

def sevenThreshold (c h : ℕ) : ℕ := exceptionThreshold c (exceptionBudget c h+1)

theorem effective_seven_prefix {c a h : ℕ} {S : Finset ℕ} (hc : Odd c)
    (large : sevenThreshold c h ≤ a) (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*c)
    (bal : Balanced c a S) : h < (S.filter (fun p => p≤ sevenRadius c h ∧ p%24=7)).card := by
  classical
  let R := sevenRadius c h
  let D := S.filter (·≤R)
  have many := effective_exception_census hc pr bal (exceptionBudget c h+1) large
  have incl : (exceptionalFinset S).filter (·≤R) ⊆ exceptionalFinset D := by
    intro x hx
    obtain ⟨exc,le⟩ := mem_filter.mp hx
    obtain ⟨mem,none⟩ := mem_filter.mp exc
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem,le⟩,
      fun ⟨q,hq,link⟩ => none ⟨q,(mem_filter.mp hq).1,link⟩⟩
  have lower := many.trans (Finset.card_le_card incl)
  have ka : exceptionStep c (exceptionRadius c (exceptionBudget c h))≤a := (le_max_right _ _).trans large
  have hk := (exceptionStep_spec c (exceptionRadius c (exceptionBudget c h))).1
  have ha : 0<a := by omega
  by_contra! few
  have small : (D.filter (fun p => p%24=7)).card≤h := by simpa [D,R,filter_filter] using few
  have up := prefix_exception_bound ha hc bal pr (filter_subset ..) (closed_size_prefix ha pr) small
  exact (Nat.not_succ_le_self _) (lower.trans up)

theorem effective_seven_bound {c a h : ℕ} {S : Finset ℕ} (hc : Odd c)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*c) (bal : Balanced c a S)
    (cap : (S.filter (fun p => p%24=7)).card≤h) : a < sevenThreshold c h := by
  by_contra! large
  have many := effective_seven_prefix hc large pr bal
  have sub : S.filter (fun p => p≤ sevenRadius c h ∧ p%24=7) ⊆ S.filter (fun p => p%24=7) :=
    fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.2⟩
  exact (not_lt_of_ge ((card_le_card sub).trans cap)) many

#print axioms effective_seven_prefix
#print axioms effective_seven_bound
end ClassSeven
