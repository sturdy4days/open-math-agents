import Residual19

/-! Two- and three-adic budgets for the residual squarefree product. -/
namespace UnitaryForest
open Finset
open scoped BigOperators Classical

theorem residual_valuations {a : ℕ} {Q : Finset ℕ} (pr : ∀ q ∈ Q, q.Prime)
    (h2 : 2 ∉ Q) (h3 : 3 ∉ Q)
    (eqn : 2^22*(2^a+1)*(∏ q ∈ Q, (q+1)) = 2^a*3^14*(∏ q ∈ Q, q)) :
    22 ≤ a ∧ (2^a+1).factorization 3 + (∑ q ∈ Q, (q+1).factorization 3) = 14 := by
  have positive : 0 < ∏ q ∈ Q, q := prod_pos (fun q hq => (pr q hq).pos)
  have next : 0 < ∏ q ∈ Q, (q+1) := prod_pos (fun _ _ => by omega)
  have fact (r : ℕ) : (2^22).factorization r + (2^a+1).factorization r +
      (∑ q ∈ Q, (q+1).factorization r) =
      (2^a).factorization r + (3^14).factorization r + (∑ q ∈ Q, q.factorization r) := by
    have h := congrArg (fun x : ℕ => x.factorization r) eqn
    change (2^22*(2^a+1)*(∏ q ∈ Q, (q+1))).factorization r =
      (2^a*3^14*(∏ q ∈ Q, q)).factorization r at h
    rw [Nat.factorization_mul (by positivity) next.ne', Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply] at h
    rw [Nat.factorization_mul (by positivity) positive.ne', Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_prod (fun q hq => (pr q hq).ne_zero), Finsupp.finsetSum_apply] at h
    exact h
  have no (r : ℕ) (rp : r.Prime) (absent : r ∉ Q) : (∑ q ∈ Q, q.factorization r)=0 := by
    apply sum_eq_zero
    intro q hq
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact absent (((Nat.prime_dvd_prime_iff_eq rp (pr q hq)).mp hd).symm ▸ hq)
  have f2 := fact 2
  have f3 := fact 3
  rw [no 2 Nat.prime_two h2] at f2
  rw [no 3 Nat.prime_three h3] at f3
  simp only [Nat.prime_two.factorization_pow,Nat.prime_three.factorization_pow,
    Finsupp.single_eq_same,Finsupp.single_eq_of_ne (by decide : (2:ℕ) ≠ 3),
    Finsupp.single_eq_of_ne (by decide : (3:ℕ) ≠ 2),zero_add,add_zero] at f2 f3
  omega

end UnitaryForest
