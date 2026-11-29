import SingularCount
import PlaneSampling

/-! Quantitative equivalence between a large bounded-degree zero set in W and
positive singular-sample density for the full bivariate evaluation space.
Samples are ordered tuples drawn with replacement. -/
namespace CurveSampling
open Finset MvPolynomial PlaneSampling
open scoped Classical

abbrev sampleSize (d : ℕ) := (d+2).choose 2

noncomputable def singularSamples (W : Finset Plane) (d : ℕ) : Finset (Fin (sampleSize d) → W) :=
  univ.filter (bad (fun x:W=>row d x.val) (sampleSize d))

theorem plane_sandwich (W : Finset Plane) (d : ℕ) :
    ∃F : MvPolynomial (Fin 2) ℝ, F≠0 ∧ F.totalDegree≤d ∧
      (W.filter (fun p=>eval (fun i=>p i) F=0)).card^(sampleSize d) ≤ (singularSamples W d).card ∧
      (singularSamples W d).card ≤ sampleSize d * (W.filter (fun p=>eval (fun i=>p i) F=0)).card *
        W.card^(sampleSize d-1) := by
  have pos : 0 < sampleSize d := Nat.choose_pos (by omega)
  have : FiniteDimensional ℝ (Space d) := Module.finite_of_finrank_pos (by rw [finrank]; exact pos)
  obtain ⟨v,nz,lower,upper⟩ := singular_sandwich (fun x:W=>row d x.val) pos (finrank d).symm
  obtain ⟨F,ne,deg,cut⟩ := polynomial_of_row W v nz
  have sz : (zeros (fun x:W=>row d x.val) v).card = (W.filter (fun p=>eval (fun i=>p i) F=0)).card := by
    rw [cut]
    change (W.attach.filter (fun x:W=>row d x.val v=0)).card = _
    rw [filter_attach (fun p=>row d p v=0),card_map,card_attach]
  rw [sz,Fintype.card_coe] at upper
  rw [sz] at lower
  exact ⟨F,ne,deg,lower,upper⟩

theorem plane_fraction (W : Finset Plane) (d : ℕ) {δ : ℝ} (nonempty : W.Nonempty)
    (many : δ*(W.card:ℝ)^sampleSize d ≤ ((singularSamples W d).card:ℝ)) :
    ∃F : MvPolynomial (Fin 2) ℝ, F≠0 ∧ F.totalDegree≤d ∧
      δ*(W.card:ℝ)/(sampleSize d:ℝ) ≤ ((W.filter (fun p=>eval (fun i=>p i) F=0)).card:ℝ) := by
  obtain ⟨F,ne,deg,_,upper⟩ := plane_sandwich W d
  refine ⟨F,ne,deg,?_⟩
  let m := sampleSize d
  let Z := (W.filter (fun p=>eval (fun i=>p i) F=0)).card
  have pos : 0 < m := Nat.choose_pos (by omega)
  have mreal : (0:ℝ) < m := by exact_mod_cast pos
  have wreal : (0:ℝ) < W.card := by exact_mod_cast card_pos.mpr nonempty
  have bound : δ*(W.card:ℝ)^m ≤ ((m:ℝ)*Z)*(W.card:ℝ)^(m-1) := by
    exact many.trans (by exact_mod_cast upper)
  have sub : m-1+1=m := by omega
  have power : (W.card:ℝ)^m = (W.card:ℝ)^(m-1)*(W.card:ℝ) := by rw [←pow_succ,sub]
  rw [power] at bound
  have canceled : δ*(W.card:ℝ) ≤ (m:ℝ)*Z := by
    apply (mul_le_mul_iff_left₀ (pow_pos wreal (m-1))).mp
    calc
      (δ*W.card)*(W.card:ℝ)^(m-1) = δ*((W.card:ℝ)^(m-1)*W.card) := by ring
      _ ≤ _ := bound
  exact (div_le_iff₀ mreal).mpr (by simpa [mul_comm] using canceled)

#print axioms plane_sandwich
#print axioms plane_fraction
end CurveSampling
