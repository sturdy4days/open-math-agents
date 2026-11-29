import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Real.Basic

/-! For a short independent tuple of linear evaluation rows, every next
row that introduces a dependence annihilates a single nonzero vector. -/
namespace CurveSampling
open Finset
open scoped Classical

variable {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

noncomputable def zeros (ev : I → Module.Dual ℝ V) (v : V) : Finset I :=
  univ.filter fun x => ev x v=0

def bad (ev : I → Module.Dual ℝ V) (n : ℕ) (t : Fin n → I) : Prop :=
  ¬LinearIndependent ℝ (ev ∘ t)

theorem extensions {ev : I → Module.Dual ℝ V} {n : ℕ} {t : Fin n → I}
    (short : n < Module.finrank ℝ V) (good : ¬bad ev n t) :
    ∃v : V,v≠0 ∧ (univ.filter (fun x:I=>bad ev (n+1) (Fin.cons x t))) ⊆ zeros ev v := by
  classical
  let L : V →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi (fun j=>ev (t j))
  have hdim : Module.finrank ℝ (Fin n→ℝ) < Module.finrank ℝ V := by simpa using short
  obtain ⟨v,hv,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f:=L) hdim)
  have zero : ∀j,ev (t j) v=0 := fun j => congrFun ((LinearMap.mem_ker.mp hv) : L v=0) j
  refine ⟨v,nz,?_⟩
  intro x hx
  have sg := (mem_filter.mp hx).2
  have indep : LinearIndependent ℝ (ev ∘ t) := not_not.mp good
  have inside : ev x∈Submodule.span ℝ (Set.range (ev ∘ t)) := by
    by_contra outside
    exact sg (by rw [Fin.comp_cons]; exact linearIndependent_finCons.mpr ⟨indep,outside⟩)
  let H : Submodule ℝ (Module.Dual ℝ V) := (Module.Dual.eval ℝ V v).ker
  have sub : Submodule.span ℝ (Set.range (ev ∘ t)) ≤ H := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact zero j
  exact mem_filter.mpr ⟨mem_univ _,sub inside⟩

omit [FiniteDimensional ℝ V] in
theorem best_zero_set (ev : I → Module.Dual ℝ V) (pos : 0 < Module.finrank ℝ V) :
    ∃v : V,v≠0 ∧ ∀u : V,u≠0 → (zeros ev u).card ≤ (zeros ev v).card := by
  classical
  let scores := (range (Fintype.card I+1)).filter (fun n=>∃v:V,v≠0 ∧ (zeros ev v).card=n)
  have eligible (u:V) (nu:u≠0) : (zeros ev u).card∈scores := by
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _)),u,nu,rfl⟩
  have : Nontrivial V := Module.nontrivial_of_finrank_pos pos
  obtain ⟨u,nu⟩ := exists_ne (0:V)
  have sn : scores.Nonempty := ⟨_,eligible _ nu⟩
  obtain ⟨v,nv,e⟩ := (mem_filter.mp (scores.max'_mem sn)).2
  exact ⟨v,nv,fun u nu=>e ▸ scores.le_max' _ (eligible u nu)⟩

#print axioms extensions
#print axioms best_zero_set
end CurveSampling
