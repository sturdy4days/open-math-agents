import Min5Cells21

/-! The exact seed and core valuation certificate applied to a balanced completion. -/
namespace Min5Cells
open SeedMin FixedCore

theorem lower {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (pw : ∀ p∈c.primeFactors, 2≤c.factorization p)
    (mode : ∃ m, Odd m ∧ a=2^5*m) (bal : Balanced c a S)
    (pr : ∀ p∈S, p.Prime ∧ ¬p∣2^a*c) : 18498526875 ≤ c := by
  have gd : 4294967297 ∣ 2^a+1 := binary_factor mode
  have H := exact_of_balance ha hc pw gd bal pr
  by_contra! small
  exact t677 H small (exact_initial 4294967297 c S)

#print axioms lower
end Min5Cells
