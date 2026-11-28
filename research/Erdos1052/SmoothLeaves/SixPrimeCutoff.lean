import E19Model

/-! A six-prime obstruction from the exact residual abundancy. -/
namespace UnitaryForest
open Finset
open scoped BigOperators Classical

/-- The six indicated residual primes already exceed even the limiting abundancy. -/
theorem six_prime_cutoff {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2∣n ↔ p=3) (e : n.factorization 3=19) :
    ¬ ({17,47,53,67,71,127}:Finset ℕ) ⊆ residual n := by
  intro sub
  let K : Finset ℕ := {17,47,53,67,71,127}
  let w := fun p : ℕ => ((p+1:ℚ)/p)
  have larger : (3^14:ℚ)/2^22 < ∏ p ∈ K, w p := by norm_num [K,w,Finset.prod_insert,Finset.prod_singleton]
  have extra : 1 ≤ ∏ p ∈ residual n \ K, w p := by
    apply Finset.one_le_prod
    intro p hp
    have h : p ∈ n.primeFactors := mem_of_mem_erase (mem_of_mem_erase
      (mem_sdiff.mp (mem_sdiff.mp hp).1).1)
    have ppos := (Nat.prime_of_mem_primeFactors h).pos
    have pq : (0:ℚ)<p := by exact_mod_cast ppos
    exact (one_le_div pq).mpr (by linarith)
  have nonneg : 0 ≤ ∏ p ∈ K, w p := le_trans (by positivity) larger.le
  have link : (∏ p ∈ K, w p) ≤ ∏ p ∈ residual n, w p := by
    rw [← prod_sdiff (f:=w) sub]
    exact le_mul_of_one_le_left nonneg extra
  have top := (registered_residual hn repeatOdd e).2.2
  change (∏ p ∈ residual n, w p) = _ at top
  rw [top] at link
  have impossible := larger.trans_le link
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at impossible
  norm_num at impossible
  linarith

end UnitaryForest
