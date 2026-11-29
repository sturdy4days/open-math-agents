import EntryRows
import TupleCount

/-! A positive proportion of singular ordered samples forces a large
zero set; conversely samples entirely in a zero set of a nonzero vector are
singular at the full dimension. Sampling allows repeated points. -/
namespace CurveSampling
open Finset
open scoped Classical

variable {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem singular_upper (ev : I → Module.Dual ℝ V) {m : ℕ}
    (positive : 0 < m) (size : m ≤ Module.finrank ℝ V) :
    ∃v:V,v≠0 ∧ (univ.filter (bad ev m)).card ≤ m*(zeros ev v).card*(Fintype.card I)^(m-1) := by
  obtain ⟨v,nz,best⟩ := best_zero_set ev (positive.trans_le size)
  refine ⟨v,nz,OMA.TupleCount.bad_tuple_count (bad ev) m _ positive ?_ ?_⟩
  · intro t
    exact fun h => h (linearIndependent_empty_type)
  · intro n small t good
    obtain ⟨u,nu,sub⟩ := extensions (small.trans_le size) good
    exact (card_le_card sub).trans (best _ nu)

omit [Fintype I] in
theorem singular_if_zero {ev : I → Module.Dual ℝ V} {m : ℕ} (dim : m=Module.finrank ℝ V)
    (t:Fin m→I) {u:V} (ne:u≠0) (vanish:∀j,ev (t j) u=0) : bad ev m t := by
  intro indep
  have rs := indep.span_eq_top_of_card_eq_finrank' (by
    rw [Fintype.card_fin,Subspace.dual_finrank_eq,dim])
  have sub : Submodule.span ℝ (Set.range (ev ∘ t)) ≤ (Module.Dual.eval ℝ V u).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact vanish j
  rw [rs] at sub
  have trivial : Module.Dual.eval ℝ V u=0 := by
    ext f
    exact sub (Submodule.mem_top : f∈(⊤:Submodule ℝ (Module.Dual ℝ V)))
  exact ne ((Module.eval_apply_injective ℝ) (by simpa using trivial))

theorem singular_lower {m : ℕ} (dim : m=Module.finrank ℝ V)
    (ev : I → Module.Dual ℝ V) {u : V} (ne:u≠0) :
    (zeros ev u).card^m ≤ (univ.filter (bad ev m)).card := by
  classical
  let Z := zeros ev u
  let embed : (Fin m → Z) → (Fin m → I) := fun t j => (t j).val
  have image : Set.MapsTo embed (univ : Finset (Fin m → Z)) (univ.filter (bad ev m)) := by
    intro t _
    exact mem_filter.mpr ⟨mem_univ _,singular_if_zero dim (embed t) ne
      (fun j=>(mem_filter.mp (t j).property).2)⟩
  have inj : Function.Injective embed := by
    intro f g eq
    funext j
    exact Subtype.ext (congrFun eq j)
  simpa [Z,Fintype.card_fun] using card_le_card_of_injOn embed image inj.injOn

theorem singular_sandwich (ev : I → Module.Dual ℝ V) {m : ℕ}
    (pos : 0 < m) (dim : m=Module.finrank ℝ V) :
    ∃v:V,v≠0 ∧ (zeros ev v).card^m ≤ (univ.filter (bad ev m)).card ∧
        (univ.filter (bad ev m)).card ≤ m*(zeros ev v).card*(Fintype.card I)^(m-1) := by
  obtain ⟨v,ne,upper⟩ := singular_upper ev pos dim.le
  exact ⟨v,ne,singular_lower dim ev ne,upper⟩

#print axioms singular_sandwich
end CurveSampling
