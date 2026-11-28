import QuinticGeometry
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Hilbert's Nullstellensatz puts the nonzero mixed numerator and all partial derivatives at one point. -/
namespace QuinticTop
open MvPolynomial

theorem exists_zero_and_nonzero {k σ : Type*} [Field k] [IsAlgClosed k] [Finite σ]
    {f g : MvPolynomial σ k} (pf : Prime f) (hg : ¬f∣g) :
    ∃ x : σ → k, eval x f=0 ∧ eval x g≠0 := by
  classical
  let J : Ideal (MvPolynomial σ k) := Ideal.span {f}
  have primeJ : J.IsPrime := (Ideal.span_singleton_prime pf.ne_zero).mpr pf
  by_contra! absent
  have mem : g ∈ vanishingIdeal k (zeroLocus k J) := by
    intro x hx
    have z := hx f (Ideal.subset_span (Set.mem_singleton f))
    exact absent x z
  rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus] at mem
  exact hg (Ideal.mem_span_singleton.mp mem)

theorem quintic_regular_avoiding (a b : ℂ) (E : Ternary ℂ) (not_exceptional : ¬quinticSurface a b ∣ E) :
    ∃ w : Fin 3 → ℂ, eval w (quinticSurface a b) = 0 ∧
      (∀ i : Fin 3, eval w (pderiv i (quinticSurface a b)) ≠ 0) ∧
      eval w (numerator (quinticSurface a b)) ≠ 0 ∧ eval w E≠0 := by
  let f := quinticSurface a b
  obtain ⟨irr,der,nd⟩ := quintic_geometry a b
  have prime : Prime f := irr.prime
  have fd : f.totalDegree=3 := (quintic_exact_degrees a b).1
  have lead : Leading 3 f (homogeneousComponent 3 f) := ⟨fd.le,rfl⟩
  have ndiff (i : Fin 3) : ¬ f ∣ pderiv i f := by
    intro d
    have low := (lead.pderiv i).bound
    have hi := totalDegree_le_of_dvd_of_isDomain d (der i)
    omega
  have nprod : ¬ f ∣ firstD f * numerator f := by
    intro d
    have dx := (prime.dvd_mul.mp d).resolve_right nd
    change f ∣ pderiv 2 f * pderiv 0 f * pderiv 1 f at dx
    have dz := (prime.dvd_mul.mp dx).resolve_right (ndiff 1)
    exact ndiff 2 ((prime.dvd_mul.mp dz).resolve_right (ndiff 0))
  have avoid : ¬ f ∣ (firstD f * numerator f) * E := by
    intro d
    exact (prime.dvd_mul.mp d).elim nprod not_exceptional
  obtain ⟨w,z,combined⟩ := exists_zero_and_nonzero prime avoid
  have pair : eval w (firstD f * numerator f)≠0 ∧ eval w E≠0 := by
    simpa only [map_mul,mul_ne_zero_iff] using combined
  obtain ⟨good,ew⟩ := pair
  have h : ((eval w (pderiv 2 f)≠0 ∧ eval w (pderiv 0 f)≠0) ∧ eval w (pderiv 1 f)≠0) ∧
      eval w (numerator f)≠0 := by simpa only [firstD,map_mul,mul_ne_zero_iff] using good
  refine ⟨w,z,?_,h.2,ew⟩
  intro i
  fin_cases i
  · exact h.1.1.2
  · exact h.1.2
  · exact h.1.1.1

theorem quintic_regular_witness (a b : ℂ) :
    ∃ w : Fin 3 → ℂ, eval w (quinticSurface a b) = 0 ∧
      (∀ i : Fin 3, eval w (pderiv i (quinticSurface a b)) ≠ 0) ∧
      eval w (numerator (quinticSurface a b)) ≠ 0 := by
  have prime : Prime (quinticSurface a b) := (quintic_irreducible a b).prime
  obtain ⟨w,z,der,num,_⟩ := quintic_regular_avoiding a b 1 prime.not_dvd_one
  exact ⟨w,z,der,num⟩

#print axioms quintic_regular_avoiding
#print axioms quintic_regular_witness
end QuinticTop
