import PlanarNullity
import Submission

/-! The local comparison-test family on shared origins can be bounded by
the sharp interpolation nullity. -/
namespace SharpDesign
open Finset EuclideanGeometry
open scoped Classical

theorem local_gluing_two {V E:Type} [Fintype V] [Fintype E]
    (K : Submodule ℝ (V→ℝ)) (x y z:E→V) (t:E→ℝ)
    (interp:∀f∈K,∀e,f (z e)=(1-t e)*f (x e)+t e*f (y e))
    (good:(V→ℝ)→Prop) (k n:ℕ) (capacity:(k+2)*Module.finrank ℝ K≤2*n)
    (trials:∀F:Finset (E×E), (∀q∈F,x q.1=x q.2) → (k+2)*F.card≤2*n →
      ∃f∈K,good f ∧ ∀q∈F,
        (t q.1*(1-t q.2))*f (y q.1)=(t q.2*(1-t q.1))*f (y q.2)) :
    ∃f∈K,good f ∧ ∀e e',x e=x e' →
      t e*f (y e)*f (z e')=t e'*f (y e')*f (z e) := by
  apply OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R1.Erdos101LinearReduction.local_gluing
    K x y z t interp good 6 (Module.finrank ℝ K) le_rfl
  intro F shared small
  have card:F.card≤Module.finrank ℝ K := by omega
  exact trials F shared ((Nat.mul_le_mul_left (k+2) card).trans capacity)

theorem planar_local_tests :
  ∀ (W : Finset ℝ²) (T : Finset (W × W × W)) (t : T → ℝ) (k : ℕ),
    let v (e : W × W × W) : Finset W := {e.1,e.2.1,e.2.2}
    let S := T.biUnion v
    (∀ p ∈ S, k ≤ (T.filter (fun e => p ∈ v e)).card) →
    (∀ e : T, (v e).card = 3 ∧ ((e.val.2.2 : W) : ℝ²) =
      (1-t e) • (e.val.1 : ℝ²) + t e • (e.val.2.1 : ℝ²)) →
    (T : Set (W × W × W)).InjOn (fun e => line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]) →
    ∀ K : Submodule ℝ (W → ℝ), (∀ f, f ∈ K ↔
      (∀ p ∉ S, f p = 0) ∧ ∀ e : T,
        f e.val.2.2 = (1-t e)*f e.val.1 + t e*f e.val.2.1) →
    ∀good:(W→ℝ)→Prop,
      (∀F:Finset (T×T), (∀q∈F,q.1.val.1=q.2.val.1) → (k+2)*F.card≤2*S.card →
        ∃f∈K,good f ∧ ∀q∈F,
          (t q.1*(1-t q.2))*f q.1.val.2.1=(t q.2*(1-t q.1))*f q.2.val.2.1) →
      ∃f∈K,good f ∧ ∀e e':T,e.val.1=e'.val.1 →
        t e*f e.val.2.1*f e'.val.2.2=t e'*f e'.val.2.1*f e.val.2.2 := by
  intro W T t k
  dsimp only
  intro degree geom inj K memK good trials
  exact local_gluing_two K (fun e:T=>e.val.1) (fun e:T=>e.val.2.1) (fun e:T=>e.val.2.2)
    t (fun f hf=>((memK f).mp hf).2) good k _ (planar_nullity W T t k degree geom inj K memK) trials

#print axioms planar_local_tests

#print axioms local_gluing_two
end SharpDesign
