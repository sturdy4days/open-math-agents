import Min7Cells11

/-! The relaxed prime-support certificate applied to an actual balanced completion. -/
namespace Min7Cells
open SeedMin FixedCore

theorem lower {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (pw : ∀ p∈c.primeFactors, 2≤c.factorization p)
    (mode : ∃ m, Odd m ∧ a=2^7*m) (bal : Balanced c a S)
    (pr : ∀ p∈S, p.Prime ∧ ¬p∣2^a*c) : 5919463028121818164171875 ≤ c := by
  have gd : 340282366920938463463374607431768211457 ∣ 2^a+1 := binary_factor mode
  have H := of_balance ha hc pw gd bal pr
  by_contra! small
  exact t450 H small (initial 340282366920938463463374607431768211457 S)

#print axioms lower
end Min7Cells
