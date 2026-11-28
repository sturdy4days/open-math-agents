import RawPrices

/-! Omit screened-out factors from each block of the integer product certificate. -/

namespace UnitaryCost

open FixedProduct

def candidateBlock (j : ℕ) : List ℕ :=
  ((List.range 100).map (fun i => 100*j+i)).filter candidate

def runList (s : Scenario) (acc : ℕ) : List ℕ → ℕ
  | [] => acc
  | p :: ps => runList s (step true acc (leftPrice s p) (rightPrice s p)) ps

private theorem runList_append (s : Scenario) (l r : List ℕ) (acc : ℕ) :
    runList s acc (l ++ r) = runList s (runList s acc l) r := by
  induction l generalizing acc with
  | nil => rfl
  | cons p ps ih => exact ih _

private theorem dense_eq_sparse (s : Scenario) (start acc n : ℕ) :
    runList s acc (((List.range n).map (fun i => start+i)).filter candidate) =
      run candidate (leftPrice s) (rightPrice s) start acc n := by
  induction n with
  | zero => simp [runList, run]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.filter_append, runList_append, ih]
    cases hc : candidate (start+n) <;> simp [hc, runList, run, step]

theorem runList_candidateBlock (s : Scenario) (j acc : ℕ) :
    runList s acc (candidateBlock j) = block s j acc :=
  dense_eq_sparse s (100*j) acc 100

private theorem product_eq_filtered (s : Scenario) (start n : ℕ) :
    (∏ i ∈ Finset.range n, donorBonus s (start+i)) =
      ((((List.range n).map (fun i => start+i)).filter candidate).map
        (fun p => factor true (leftPrice s p) (rightPrice s p))).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, List.range_succ, List.map_append, List.filter_append,
      List.map_append, List.prod_append, ← ih]
    cases hc : candidate (start+n) <;> simp [hc, donorBonus_eq_factor, factor]

theorem candidateBlock_product (s : Scenario) (j : ℕ) :
    (∏ i ∈ Finset.range 100, donorBonus s (100*j+i)) =
      ((candidateBlock j).map (fun p => factor true (leftPrice s p) (rightPrice s p))).prod :=
  product_eq_filtered s (100*j) 100

theorem sparse_block_bound (s : Scenario) (j acc : ℕ) {ls : List ℕ} (h : ls = candidateBlock j) :
    (acc : ℚ) * (∏ i ∈ Finset.range 100, donorBonus s (100*j+i)) ≤ runList s acc ls := by
  rw [h, runList_candidateBlock]
  exact block_bound _ _ _

end UnitaryCost
