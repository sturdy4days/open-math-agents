import NineOrder
import NineExact

/-! Exact Ramsey extrema at order nine on the registered Erdős problem's definitions. -/
namespace NineFromTen
open SimpleGraph BBHExtension

theorem identity9 : decode 9 nineCode = BBHRange.template 9 2251801971660822 := by
  ext i j
  revert i j
  decide +kernel

theorem certificate : BBHRange.Cert 9 2251801971660822 := by
  apply BBHFinite.certificate_of_universal (by decide)
  intro C tri
  exact identity9 ▸ universal C tri

/-- Literal embedding form of the nine-vertex host problem, valid at every maximum degree. -/
theorem found (C : SimpleGraph (Fin 17)) (tri : C.CliqueFree 3) :
    ∃ f : Fin 9 ↪ Fin 17, ∀ i j, i<j →
      (2251801971660822 : ℕ).testBit (i.val*9+j.val)=false → ¬ C.Adj (f i) (f j) := by
  have blue := universal C tri
  rw [identity9] at blue
  obtain ⟨u⟩ := blue
  refine ⟨u.toEmbedding,fun i j lt bit => ?_⟩
  apply (u.toHom.map_adj (?_ : (BBHRange.template 9 2251801971660822).Adj i j)).2
  exact ⟨ne_of_lt lt,by simpa only [min_eq_left lt.le,max_eq_right lt.le] using bit⟩

theorem values : Erdos1182.F 9 = 16 ∧ Erdos1182.f 9 = 27 :=
  BBHRange.nine_exact certificate

/-- The connected 27-edge witness has Ramsey number seventeen against a triangle. -/
theorem ramsey : SimpleGraph.graphRamsey (⊤ : SimpleGraph (Fin 3))
    (BBHRange.template 9 2251801971660822) = 17 := by
  apply (BBHRange.cert_iff_good (by decide) ?_).1 certificate
  have hub : ∀ i : Fin 9, i=7 ∨ (BBHRange.template 9 2251801971660822).Adj 7 i := by decide
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨7,fun i => ?_⟩
  rcases hub i with rfl|edge
  · exact Reachable.refl _
  · exact edge.reachable

end NineFromTen
#print axioms NineFromTen.certificate
#print axioms NineFromTen.found
#print axioms NineFromTen.values
#print axioms NineFromTen.ramsey
