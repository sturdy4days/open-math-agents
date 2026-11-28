import PrimaryTableRoots
import FinalValues

/-! Reduction for the registered primary order-ten template, using its verified secondary predecessor. -/
namespace PrimaryTen
open SimpleGraph BBHExtension

theorem registered : PrimaryShapes.primary = BBHRange.template 10 618970019714747783169716278 := by
  ext i j
  unfold PrimaryShapes.primary
  revert i j
  decide +kernel

theorem counterexample (C : SimpleGraph (Fin 19)) (tri : C.CliqueFree 3)
    (avoid : ¬ BBHRange.template 10 618970019714747783169716278 ⊑ Cᶜ) :
    ∃ X : SimpleGraph (Fin 19), C≤X ∧ Maximal (fun D => D.CliqueFree 3) X ∧
      ∃ t : Fin 50, t∉eliminated ∧ ∃ b : Fin 10 ↪ Fin 19,
       (∀ i j, X.Adj (b i) (b j) ↔ (decode 10 (PrimaryShapes.representative t)).Adj i j) ∧
       ∃ r, RamseyClauses.Scene 19 10 (PrimaryShapes.representative t) (2^45-1-17592195491447) r := by
  classical
  obtain ⟨X,le,maxX⟩ := Finite.exists_le_maximal (p:=fun D : SimpleGraph (Fin 19) => D.CliqueFree 3) tri
  refine ⟨X,le,maxX,?_⟩
  apply roots X maxX ((FiniteTen.exact_order 19).mpr (by decide) X maxX.1)
  rw [registered]
  exact fun blue => avoid (blue.mono_right (compl_le_compl le))

theorem certificate_of_remaining
    (cases : ∀ t : Fin 50, t∉eliminated → ∀ r, ¬ RamseyClauses.Scene 19 10
      (PrimaryShapes.representative t) (2^45-1-17592195491447) r) :
    BBHRange.Cert 10 618970019714747783169716278 := by
  apply BBHFinite.certificate_of_universal (by decide)
  intro C tri
  by_contra avoid
  obtain ⟨_,_,_,t,live,_,_,r,model⟩ := counterexample C tri avoid
  exact cases t live r model
end PrimaryTen
#print axioms PrimaryTen.registered
#print axioms PrimaryTen.counterexample
#print axioms PrimaryTen.certificate_of_remaining
