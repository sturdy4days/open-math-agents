import SparseProduct

/-! Fixed-point bounds for the number of distinct odd prime divisors. -/

namespace UnitaryCost

open FixedProduct

def rankRightPrice (s : Scenario) (p : ℕ) : Fraction :=
  if allowedSimple s p then raw p 1 1 (slots s p) else (1,1)

theorem rankRightPrice_pos (s : Scenario) (p : ℕ) : 0 < (rankRightPrice s p).2 := by
  unfold rankRightPrice
  split <;> first | exact raw_pos _ _ _ _ | decide

def rankBonus (s : Scenario) (p : ℕ) : ℚ :=
  factor (candidate p) (leftPrice s p) (rankRightPrice s p)

theorem rankBonus_ge_one (s : Scenario) (p : ℕ) : 1 ≤ rankBonus s p := by
  unfold rankBonus factor
  split <;> simp

def rankRunList (s : Scenario) (acc : ℕ) : List ℕ → ℕ
  | [] => acc
  | p :: ps => rankRunList s (step true acc (leftPrice s p) (rankRightPrice s p)) ps

private theorem rankRunList_append (s : Scenario) (l r : List ℕ) (acc : ℕ) :
    rankRunList s acc (l ++ r) = rankRunList s (rankRunList s acc l) r := by
  induction l generalizing acc with
  | nil => rfl
  | cons p ps ih => exact ih _

private theorem rank_dense_eq_sparse (s : Scenario) (start acc n : ℕ) :
    rankRunList s acc (((List.range n).map (fun i => start+i)).filter candidate) =
      run candidate (leftPrice s) (rankRightPrice s) start acc n := by
  induction n with
  | zero => simp [rankRunList, run]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.filter_append, rankRunList_append, ih]
    cases hc : candidate (start+n) <;> simp [hc, rankRunList, run, step]

theorem rankJoin (s : Scenario) (w : ℕ → ℕ) (b : ℕ)
    (h : ∀ j < b, rankRunList s (w j) (candidateBlock j) ≤ w (j+1)) :
    (w 0:ℚ) * (∏ p ∈ Finset.range (100*b), rankBonus s p) ≤ w b := by
  rw [Nat.mul_comm 100 b]
  apply le_blocks candidate (leftPrice s) (rankRightPrice s) w 100 b
    (fun p => raw_pos _ _ _ _) (rankRightPrice_pos _)
  intro j hj
  rw [Nat.mul_comm j 100, ← rank_dense_eq_sparse]
  exact h j hj

end UnitaryCost
