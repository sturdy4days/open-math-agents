import DeterminingSet
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Interpolation on a linear triple system gives a (3,k,1) design matrix.
This is the input required by Dvir--Saraf--Wigderson, Corollary 1.4. -/
namespace TripleClosure
open Finset
variable {I E : Type*} [DecidableEq I]

def vertices (x y z : E→I) (e:E) : Finset I := {x e,y e,z e}

noncomputable def matrix (x y z:E→I) (t:E→ℝ) : Matrix E I ℝ := fun e i =>
  (if i=z e then 1 else 0) -
  (if i=x e then 1-t e else 0) -
  (if i=y e then t e else 0)

theorem entry_nonzero_iff {x y z:E→I} {t:E→ℝ} {e:E} {i:I}
    (dxy:x e≠y e) (dxz:x e≠z e) (dyz:y e≠z e) (t0:t e≠0) (t1:t e≠1) :
    matrix x y z t e i ≠ 0 ↔ i∈vertices x y z e := by
  by_cases hx : i=x e
  · subst i
    simp [vertices,matrix,dxy,dxz,sub_ne_zero.mpr t1]
  by_cases hy : i=y e
  · subst i
    simp [vertices,matrix,hx,dyz,t0]
  by_cases hz : i=z e
  · subst i
    simp [vertices,matrix,hx,hy]
  simp [vertices,matrix,hx,hy,hz]

theorem triple_design [Fintype I] [Fintype E]
    (x y z:E→I) (t:E→ℝ) (k:ℕ)
    (sep : ∀e,x e≠y e ∧ x e≠z e ∧ y e≠z e) (nondeg : ∀e,t e≠0 ∧ t e≠1)
    (degree : ∀i, k ≤ (univ.filter (fun e=>i∈vertices x y z e)).card)
    (linear : ∀e f i j, i≠j → i∈vertices x y z e → j∈vertices x y z e →
      i∈vertices x y z f → j∈vertices x y z f → e=f) :
    (∀e, (univ.filter (fun i=>matrix x y z t e i≠0)).card=3) ∧
    (∀i,k ≤ (univ.filter (fun e=>matrix x y z t e i≠0)).card) ∧
    (∀i j:I,i≠j →
      (univ.filter (fun e=>matrix x y z t e i≠0 ∧ matrix x y z t e j≠0)).card≤1) := by
  classical
  have nz (e:E) (i:I) := entry_nonzero_iff (i:=i) (sep e).1 (sep e).2.1 (sep e).2.2
    (nondeg e).1 (nondeg e).2
  refine ⟨?_,?_,?_⟩
  · intro e
    have eqn : univ.filter (fun i=>matrix x y z t e i≠0) = vertices x y z e := by
      ext i
      simp [nz]
    rw [eqn]
    simp [vertices,(sep e).1,(sep e).2.1,(sep e).2.2]
  · intro i
    simpa only [nz] using degree i
  · intro i j ne
    apply card_le_one.mpr
    intro e em f fm
    obtain ⟨ei,ej⟩ := (mem_filter.mp em).2
    obtain ⟨fi,fj⟩ := (mem_filter.mp fm).2
    exact linear e f i j ne ((nz e i).mp ei) ((nz e j).mp ej) ((nz f i).mp fi) ((nz f j).mp fj)

theorem row_apply [Fintype I] (x y z:E→I) (t:E→ℝ) (u:I→ℝ) (e:E) :
    ((matrix x y z t).mulVec u) e = u (z e) - (1-t e)*u (x e) - t e*u (y e) := by
  classical
  simp only [Matrix.mulVec,dotProduct,matrix,sub_mul,ite_mul,zero_mul,one_mul,
    sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem interpolation_ker [Fintype I] [Fintype E] (x y z:E→I) (t:E→ℝ) :
    LinearMap.ker (matrix x y z t).mulVecLin = interpolationSpace (univ:Finset E) x y z t := by
  ext u
  change (matrix x y z t).mulVec u=0 ↔ ∀e∈(univ:Finset E),u (z e)=(1-t e)*u (x e)+t e*u (y e)
  constructor
  · intro h e _
    have eqn := congrFun h e
    rw [row_apply] at eqn
    change _= (0:ℝ) at eqn
    linarith
  · intro h
    funext e
    rw [row_apply,h e (mem_univ e)]
    change _=(0:ℝ)
    ring

theorem rank_nullity [Fintype I] [Fintype E] (x y z:E→I) (t:E→ℝ) :
    (matrix x y z t).rank + Module.finrank ℝ (interpolationSpace (univ:Finset E) x y z t) =
      Fintype.card I := by
  rw [←interpolation_ker, Matrix.rank, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_fintype_fun_eq_card]

/-- Once the published rank bound is supplied for this matrix, nullity times
the minimum column degree is at most six times the number of columns. -/
theorem nullity_from_rank [Fintype I] [Fintype E] (x y z:E→I) (t:E→ℝ) (k:ℕ)
    (bound : k*Fintype.card I ≤ k*(matrix x y z t).rank + 6*Fintype.card I) :
    k*Module.finrank ℝ (interpolationSpace (univ:Finset E) x y z t) ≤ 6*Fintype.card I := by
  have split := congrArg (k*·) (rank_nullity x y z t)
  simp only [Nat.mul_add] at split
  omega

#print axioms rank_nullity
#print axioms nullity_from_rank
#print axioms triple_design
#print axioms row_apply
#print axioms interpolation_ker
end TripleClosure
