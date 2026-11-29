import Mathlib

/-! The replicated row cover of a sparse design matrix: choose k distinct
incident rows for each column, then retain the chosen column as part of the
index of each copied row. -/
namespace RealDesign
open Finset

theorem cover_fiber {I:Type*} [Fintype I] [DecidableEq I] (k:ℕ) (i:I) :
    (univ.filter (fun r:I×Fin k=>r.1=i)).card=k := by
  classical
  let g (z:Fin k):I×Fin k := (i,z)
  have inj : Function.Injective g := fun _ _ h=>congrArg Prod.snd h
  have eq : (univ.filter (fun r:I×Fin k=>r.1=i))=(univ:Finset (Fin k)).image g := by
    ext ⟨j,a⟩
    simp only [mem_filter,mem_univ,true_and,mem_image,g,Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨a,h.symm,rfl⟩
    · rintro ⟨_,h,_⟩
      exact h.symm
  rw [eq,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem cover_card {I:Type*} [Fintype I] (k:ℕ) :
    Fintype.card (I×Fin k)=Fintype.card I*k := by simp

theorem cover_rank {E I:Type*} [Fintype I] (A:Matrix E I ℝ) {k:ℕ} (rep:I×Fin k→E) :
    (A.submatrix rep id).rank≤A.rank := Matrix.rank_submatrix_le A rep id

theorem design_cover {E I:Type*} [Fintype E] [Fintype I] [DecidableEq E]
    (A:Matrix E I ℝ) (k:ℕ) (row : ∀e,(univ.filter (fun i=>A e i≠0)).card≤3)
    (degree:∀i,k≤(univ.filter (fun e=>A e i≠0)).card)
    (linear:∀i j,i≠j → (univ.filter (fun e=>A e i≠0 ∧ A e j≠0)).card≤1) :
    ∃rep:I×Fin k→E,(∀r,A (rep r) r.1≠0) ∧
      (∀e,(univ.filter (fun r=>rep r=e)).card≤3) ∧
      (∀i j,i≠j → (univ.filter (fun r=>A (rep r) i≠0 ∧ A (rep r) j≠0)).card≤3) := by
  classical
  choose S incident card using fun i=>Finset.exists_subset_card_eq (degree i)
  let bij (i:I) : Fin k ≃ S i := (Fintype.equivFinOfCardEq (show Fintype.card (S i)=k by simpa using card i)).symm
  let rep (r:I×Fin k) : E := (bij r.1 r.2).val
  have anchor (r:I×Fin k) : A (rep r) r.1≠0 := (mem_filter.mp (incident r.1 (bij r.1 r.2).property)).2
  have fibers (e:E) : (univ.filter (fun r=>rep r=e)).card≤3 := by
    apply le_trans (card_le_card_of_injOn (s:=univ.filter (fun r=>rep r=e))
      (t:=univ.filter (fun i=>A e i≠0)) Prod.fst ?_ ?_) (row e)
    · intro r m
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2 ▸ anchor r⟩
    · rintro ⟨i,a⟩ ma ⟨j,b⟩ mb same
      change i=j at same
      subst j
      have eq:=((mem_filter.mp ma).2).trans ((mem_filter.mp mb).2).symm
      have ab : a=b := (bij i).injective (Subtype.ext eq)
      exact congrArg (fun c:Fin k=>(i,c)) ab
  refine ⟨rep,anchor,fibers,?_⟩
  intro i j ne
  let copies:=univ.filter (fun r=>A (rep r) i≠0 ∧ A (rep r) j≠0)
  by_cases has:copies.Nonempty
  · obtain ⟨r0,h0⟩:=has
    have src {r:I×Fin k} (m:r∈copies) : rep r∈univ.filter (fun e=>A e i≠0 ∧ A e j≠0) :=
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩
    have sub : copies⊆univ.filter (fun r=>rep r=rep r0) :=
      fun r m=>mem_filter.mpr ⟨mem_univ _,card_le_one.mp (linear i j ne) _ (src m) _ (src h0)⟩
    exact (card_le_card sub).trans (fibers _)
  · change copies.card≤3
    simp [Finset.not_nonempty_iff_eq_empty.mp has]

#print axioms design_cover
#print axioms cover_fiber
#print axioms cover_rank
end RealDesign
