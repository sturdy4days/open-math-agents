import CubicOperator
import CubicWitness

/-! The mixed-derivative numerator is not divisible by any lower-degree perturbation of the ternary cubic. -/
namespace QuinticTop
open MvPolynomial CompleteCubic

private theorem h_homogeneous : H.IsHomogeneous 3 := by
  have x (i : Fin 3) : (X i : Poly).IsHomogeneous 1 := isHomogeneous_X ℂ i
  have sq (i : Fin 3) : (X i ^ 2 : Poly).IsHomogeneous 2 := by
    simpa only [pow_two] using (x i).mul (x i)
  have cube (i : Fin 3) : (X i ^ 3 : Poly).IsHomogeneous 3 := by
    simpa only [pow_succ _ 2] using (sq i).mul (x i)
  exact (((((((((cube 0).add (cube 1)).add (cube 2)).add ((sq 0).mul (x 1))).add ((sq 0).mul (x 2))).add ((sq 1).mul (x 0))).add ((sq 1).mul (x 2))).add ((sq 2).mul (x 0))).add ((sq 2).mul (x 1))).add (((x 0).mul (x 1)).mul (x 2))

private theorem h_nonzero : H ≠ 0 := by
  intro z
  have h := congrArg (eval (fun _ : Fin 3 => (1:ℂ))) z
  norm_num [H] at h

theorem all_lower_perturbations (r : Poly) (hr : r.totalDegree < 3) :
    ¬(H+r) ∣ numerator (H+r) := by
  have lead : Leading 3 (H+r) H := by
    simpa only [add_zero] using (Leading.homogeneous h_homogeneous).add (Leading.lower hr)
  apply cubic_divisibility_obstruction lead h_nonzero (fun j => if j=0 then 1 else if j=1 then Complex.I else 0)
  · exact CompleteCubic.witness.1
  · change CompleteCubic.atPoint P ≠ 0
    rw [CompleteCubic.witness.2.2.2.2]
    exact mul_ne_zero (by norm_num) Complex.I_ne_zero

noncomputable def quinticSurface (a b : ℂ) : Poly :=
  H + (C a * (X 0 + X 1 + X 2) + C b)

private theorem linear_bound (a b : ℂ) :
    (C a * (X 0 + X 1 + X 2) + C b : Poly).totalDegree < 3 := by
  have h01 : ((X 0 + X 1 : Poly)).totalDegree ≤ 1 := by
    simpa using totalDegree_add (X 0 : Poly) (X 1)
  have hxyz : ((X 0 + X 1 + X 2 : Poly)).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le h01 (by simp))
  have hmul : (C a * (X 0 + X 1 + X 2) : Poly).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by simpa using hxyz)
  have hs := (totalDegree_add (C a * (X 0 + X 1 + X 2) : Poly) (C b)).trans
    (max_le hmul (by simp))
  omega

theorem quintic_numerator_not_dvd (a b : ℂ) :
    ¬quinticSurface a b ∣ numerator (quinticSurface a b) := by
  exact all_lower_perturbations _ (linear_bound a b)

theorem degree_exact {d : ℕ} {f h : Poly} (lead : Leading d f h) (hne : h≠0) :
    f.totalDegree=d := by
  apply le_antisymm lead.bound
  by_contra! small
  exact hne (lead.part.symm.trans (homogeneousComponent_eq_zero d f small))

theorem exact_degrees_of_lower_perturbation (r : Poly) (hr : r.totalDegree<3) :
    (H+r).totalDegree=3 ∧ (numerator (H+r)).totalDegree=12 ∧
    homogeneousComponent 12 (numerator (H+r)) = P := by
  have lead : Leading 3 (H+r) H := by
    simpa only [add_zero] using (Leading.homogeneous h_homogeneous).add (Leading.lower hr)
  have nonzero : P≠0 := by
    intro hz
    have e := CompleteCubic.witness.2.2.2.2
    rw [hz,map_zero] at e
    exact (mul_ne_zero (by norm_num : (320:ℂ)≠0) Complex.I_ne_zero) e.symm
  exact ⟨degree_exact lead h_nonzero,degree_exact (lead_numerator lead) nonzero,
    (lead_numerator lead).part⟩

theorem quintic_exact_degrees (a b : ℂ) :
    (quinticSurface a b).totalDegree=3 ∧ (numerator (quinticSurface a b)).totalDegree=12 ∧
    homogeneousComponent 12 (numerator (quinticSurface a b)) = P := by
  exact exact_degrees_of_lower_perturbation _ (linear_bound a b)

#print axioms exact_degrees_of_lower_perturbation
#print axioms quintic_exact_degrees
#print axioms all_lower_perturbations
#print axioms quintic_numerator_not_dvd
end QuinticTop
