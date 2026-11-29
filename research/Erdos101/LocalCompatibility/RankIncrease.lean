import RegisteredRows

/-! An equivalent arithmetic rank test: appending any coordinate row must
increase the rank of the matrix of prescribed interpolation and pair rows. -/
namespace GainRows
variable {V:Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem rank_increases_iff (R:Set V) (w:V) :
    Module.finrank ℝ (Submodule.span ℝ R) < Module.finrank ℝ (Submodule.span ℝ (insert w R)) ↔
    w∉Submodule.span ℝ R := by
  have inclusion : Submodule.span ℝ R ≤ Submodule.span ℝ (insert w R) :=
    Submodule.span_mono (Set.subset_insert ..)
  constructor
  · intro strict mem
    have back : Submodule.span ℝ (insert w R)≤Submodule.span ℝ R :=
      Submodule.span_le.mpr (Set.insert_subset mem Submodule.subset_span)
    exact (ne_of_lt strict) (congrArg (fun D:Submodule ℝ V=>Module.finrank ℝ D) (le_antisymm inclusion back))
  · intro missing
    apply Submodule.finrank_lt_finrank_of_lt
    apply lt_of_le_of_ne inclusion
    intro eq
    exact missing (eq ▸ (Submodule.subset_span (Set.mem_insert w R)))

theorem coordinate_rank_test {W:Finset Plane} (T:Finset (Triple W)) :
    (∀p:W,coord p∉Submodule.span ℝ (actualRows W T)) ↔
    ∀p:W,Module.finrank ℝ (Submodule.span ℝ (actualRows W T)) <
      Module.finrank ℝ (Submodule.span ℝ (insert (coord p) (actualRows W T))) := by
  simp only [rank_increases_iff]

#print axioms coordinate_rank_test
end GainRows
