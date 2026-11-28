import TopForms
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Leading homogeneous components under arithmetic operations and partial derivatives. -/
namespace QuinticTop
open MvPolynomial Finset

variable {σ R : Type*} [CommRing R]

structure Leading (d : ℕ) (f h : MvPolynomial σ R) : Prop where
  bound : f.totalDegree ≤ d
  part : homogeneousComponent d f = h

namespace Leading

theorem homogeneous {d : ℕ} {h : MvPolynomial σ R} (hh : h.IsHomogeneous d) : Leading d h h :=
  ⟨hh.totalDegree_le,homogeneousComponent_eq_self hh⟩

theorem lower {d : ℕ} {f : MvPolynomial σ R} (lt : f.totalDegree<d) : Leading d f 0 :=
  ⟨lt.le,homogeneousComponent_eq_zero _ _ lt⟩

theorem add {d : ℕ} {f g h k : MvPolynomial σ R} (a : Leading d f h) (b : Leading d g k) :
    Leading d (f+g) (h+k) := ⟨(totalDegree_add _ _).trans (max_le a.bound b.bound),by rw [map_add,a.part,b.part]⟩

theorem sub {d : ℕ} {f g h k : MvPolynomial σ R} (a : Leading d f h) (b : Leading d g k) :
    Leading d (f-g) (h-k) := ⟨(totalDegree_sub _ _).trans (max_le a.bound b.bound),by rw [map_sub,a.part,b.part]⟩

theorem mul {d e : ℕ} {f g h k : MvPolynomial σ R} (a : Leading d f h) (b : Leading e g k) :
    Leading (d+e) (f*g) (h*k) := by
  have prod := totalDegree_mul f g
  have fd := a.bound
  have gd := b.bound
  refine ⟨prod.trans (Nat.add_le_add fd gd),?_⟩
  rw [←a.part,←b.part]
  by_cases left : f.totalDegree=d
  · by_cases right : g.totalDegree=e
    · rw [←left,←right,component_mul_top]
    · rw [homogeneousComponent_eq_zero _ g (by omega),
        homogeneousComponent_eq_zero _ (f*g) (by omega),mul_zero]
  · rw [homogeneousComponent_eq_zero _ f (by omega),
      homogeneousComponent_eq_zero _ (f*g) (by omega),zero_mul]

theorem pderiv {d : ℕ} {f h : MvPolynomial σ R} (a : Leading (d+1) f h) (i : σ) :
    Leading d (MvPolynomial.pderiv i f) (MvPolynomial.pderiv i h) := by
  classical
  refine ⟨?_,?_⟩
  · apply Finset.sup_le
    intro m hm
    change m.degree ≤ d
    rw [mem_support_iff, coeff_pderiv] at hm
    by_contra! high
    have bd := a.bound
    have diff : f.totalDegree < (m+Finsupp.single i 1).degree := by
      simp only [map_add,Finsupp.degree_single]
      omega
    have z := coeff_eq_zero_of_totalDegree_lt (by simpa only [Finsupp.degree_apply] using diff)
    exact hm (by rw [z,zero_mul])
  · rw [←a.part]
    ext1 m
    rw [coeff_homogeneousComponent,coeff_pderiv,coeff_pderiv,coeff_homogeneousComponent]
    simp only [map_add,Finsupp.degree_single,add_left_inj]
    split_ifs <;> simp_all

theorem eq_top {d : ℕ} {f h : MvPolynomial σ R} (a : Leading d f h) (nz : h≠0) :
    top f = h := by
  have le := a.bound
  have E : f.totalDegree = d := by
    by_contra ne
    have lt : f.totalDegree < d := lt_of_le_of_ne le ne
    exact nz (a.part.symm.trans (homogeneousComponent_eq_zero _ _ lt))
  simpa [top,E] using a.part

end Leading
end QuinticTop
