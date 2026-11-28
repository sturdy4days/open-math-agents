import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Divisibility passes to highest total-degree forms over a domain, including zero polynomials. -/
namespace QuinticTop
open MvPolynomial Finset

variable {σ R : Type*} [CommSemiring R]

theorem component_mul_top (f g : MvPolynomial σ R) :
    homogeneousComponent (f.totalDegree+g.totalDegree) (f*g) =
    homogeneousComponent f.totalDegree f * homogeneousComponent g.totalDegree g := by
  classical
  let d := f.totalDegree
  let e := g.totalDegree
  let f' := fun i => homogeneousComponent i f
  let g' := fun j => homogeneousComponent j g
  have hf : ∑ i ∈ range (d+1), f' i = f := sum_homogeneousComponent f
  have hg : ∑ j ∈ range (e+1), g' j = g := sum_homogeneousComponent g
  have part (i j : ℕ) :
      homogeneousComponent (d+e) (f' i*g' j) = if d+e=i+j then f' i*g' j else 0 :=
    homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous i f).mul
      (homogeneousComponent_isHomogeneous j g))
  change homogeneousComponent (d+e) (f*g) = f' d*g' e
  calc
    _ = homogeneousComponent (d+e) ((∑ i ∈ range (d+1), f' i)*(∑ j ∈ range (e+1), g' j)) := by rw [hf,hg]
    _ = ∑ i ∈ range (d+1), ∑ j ∈ range (e+1), (if d+e=i+j then f' i*g' j else 0) := by
      rw [sum_mul]
      simp only [mul_sum,map_sum,part]
    _ = _ := by
      rw [sum_eq_single d]
      · rw [sum_eq_single e]
        · simp
        · intro j hj hjn
          exact if_neg (by omega)
        · simp
      · intro i hi hin
        apply sum_eq_zero
        intro j hj
        have h1 := mem_range.mp hi
        have h2 := mem_range.mp hj
        exact if_neg (by omega)
      · simp

noncomputable def top (f : MvPolynomial σ R) := homogeneousComponent f.totalDegree f

theorem top_mul [NoZeroDivisors R] (f g : MvPolynomial σ R) : top (f*g) = top f*top g := by
  by_cases hf : f=0
  · simp [hf,top]
  by_cases hg : g=0
  · simp [hg,top]
  unfold top
  rw [totalDegree_mul_of_isDomain hf hg]
  exact component_mul_top f g

theorem top_dvd [NoZeroDivisors R] {f p : MvPolynomial σ R} (h : f ∣ p) : top f ∣ top p := by
  obtain ⟨g,rfl⟩ := h
  exact ⟨top g,top_mul f g⟩

theorem eval_vanishes_of_dvd [NoZeroDivisors R] (w : σ → R) {f p : MvPolynomial σ R}
    (h : f ∣ p) (z : eval w (top f)=0) : eval w (top p)=0 := by
  obtain ⟨q,eq⟩ := top_dvd h
  rw [eq,map_mul,z,zero_mul]

theorem not_dvd_of_top [NoZeroDivisors R] (w : σ → R) {f p : MvPolynomial σ R}
    (hf : eval w (top f)=0) (hp : eval w (top p)≠0) : ¬f∣p :=
  fun h => hp (eval_vanishes_of_dvd w h hf)

noncomputable def witness : Fin 3 → ℂ := ![1, Complex.I, 0]

theorem complex_not_dvd {f p : MvPolynomial (Fin 3) ℂ}
    (hf : eval witness (top f)=0) (hp : eval witness (top p)≠0) : ¬f∣p :=
  not_dvd_of_top witness hf hp

#print axioms complex_not_dvd
end QuinticTop
