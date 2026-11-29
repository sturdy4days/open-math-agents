import VeroneseSampling

namespace CurveSampling
open Finset MvPolynomial PlaneSampling
open scoped Classical

/-- Every ordered full-size sample lying on a fixed proper low-degree curve
belongs to the singular set, including samples with repeated points. -/
theorem plane_lower (W : Finset Plane) {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (ne : F≠0) (deg : F.totalDegree≤d) :
    (W.filter (fun p=>eval (fun i=>p i) F=0)).card^(sampleSize d) ≤ (singularSamples W d).card := by
  have pos : 0 < sampleSize d := Nat.choose_pos (by omega)
  have : FiniteDimensional ℝ (Space d) := Module.finite_of_finrank_pos (by rw [finrank]; exact pos)
  obtain ⟨v,nz,same⟩ := row_of_polynomial W F ne deg
  have lower := singular_lower (finrank d).symm (fun x:W=>row d x.val) nz
  change (zeros (fun x:W=>row d x.val) v).card^(sampleSize d) ≤ _ at lower
  rw [←same]
  change (W.attach.filter (fun x:W=>row d x.val v=0)).card^(sampleSize d) ≤ _ at lower
  rwa [filter_attach (fun p=>row d p v=0),card_map,card_attach] at lower

theorem singular_density_of_curve (W : Finset Plane) {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (ne : F≠0) (deg : F.totalDegree≤d) {ρ : ℝ} (hρ : 0≤ρ)
    (rich : ρ*W.card ≤ ((W.filter (fun p=>eval (fun i=>p i) F=0)).card:ℝ)) :
    ρ^(sampleSize d)*(W.card:ℝ)^(sampleSize d) ≤ ((singularSamples W d).card:ℝ) := by
  rw [←mul_pow]
  have pow := pow_le_pow_left₀ (mul_nonneg hρ (Nat.cast_nonneg W.card)) rich (sampleSize d)
  exact pow.trans (by exact_mod_cast plane_lower W ne deg)

#print axioms singular_density_of_curve
end CurveSampling
