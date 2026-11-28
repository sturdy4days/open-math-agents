import Min6Cells02

/-! The relaxed prime-support certificate applied to an actual balanced completion. -/
namespace Min6Cells
open SeedMin FixedCore

theorem lower {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (pw : ∀ p∈c.primeFactors, 2≤c.factorization p)
    (mode : ∃ m, Odd m ∧ a=2^6*m) (bal : Balanced c a S)
    (pr : ∀ p∈S, p.Prime ∧ ¬p∣2^a*c) : 5572810884375 ≤ c := by
  have gd : 18446744073709551617 ∣ 2^a+1 := binary_factor mode
  have H := of_balance ha hc pw gd bal pr
  by_contra! small
  exact t84 H small (initial 18446744073709551617 S)

#print axioms lower
end Min6Cells
