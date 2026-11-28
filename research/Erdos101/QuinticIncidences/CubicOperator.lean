import LeadingCalculus

/-! A cubic perturbation has the same degree-twelve mixed-derivative numerator as its homogeneous part. -/
namespace QuinticTop
open MvPolynomial

variable {R : Type*} [CommRing R]
abbrev Ternary (R : Type*) [CommRing R] := MvPolynomial (Fin 3) R

noncomputable def xOp (f g : Ternary R) := pderiv 2 f*pderiv 0 g - pderiv 0 f*pderiv 2 g
noncomputable def yOp (f g : Ternary R) := pderiv 2 f*pderiv 1 g - pderiv 1 f*pderiv 2 g
noncomputable def firstN (f : Ternary R) := pderiv 1 f*xOp f (pderiv 0 f) - pderiv 0 f*xOp f (pderiv 1 f)
noncomputable def firstD (f : Ternary R) := pderiv 2 f*pderiv 0 f*pderiv 1 f
noncomputable def numerator (f : Ternary R) := firstD f*yOp f (firstN f) - firstN f*yOp f (firstD f)

theorem lead_xOp {d : ℕ} {f h g k : Ternary R} (fh : Leading 3 f h) (gk : Leading (d+1) g k) :
    Leading (2+d) (xOp f g) (xOp h k) :=
  ((fh.pderiv 2).mul (gk.pderiv 0)).sub ((fh.pderiv 0).mul (gk.pderiv 2))

theorem lead_yOp {d : ℕ} {f h g k : Ternary R} (fh : Leading 3 f h) (gk : Leading (d+1) g k) :
    Leading (2+d) (yOp f g) (yOp h k) :=
  ((fh.pderiv 2).mul (gk.pderiv 1)).sub ((fh.pderiv 1).mul (gk.pderiv 2))

theorem lead_numerator {f h : Ternary R} (fh : Leading 3 f h) :
    Leading 12 (numerator f) (numerator h) := by
  have X := fh.pderiv 0
  have Y := fh.pderiv 1
  have Z := fh.pderiv 2
  have N : Leading 5 (firstN f) (firstN h) :=
    (Y.mul (lead_xOp (d:=1) fh X)).sub (X.mul (lead_xOp (d:=1) fh Y))
  have D : Leading 6 (firstD f) (firstD h) := (Z.mul X).mul Y
  exact (D.mul (lead_yOp (d:=4) fh N)).sub (N.mul (lead_yOp (d:=5) fh D))

theorem cubic_divisibility_obstruction [NoZeroDivisors R] {f h : Ternary R}
    (fh : Leading 3 f h) (hne : h≠0) (w : Fin 3 → R)
    (on_h : eval w h = 0) (off_num : eval w (numerator h) ≠ 0) : ¬f ∣ numerator f := by
  have nn : numerator h ≠ 0 := fun z => off_num (by rw [z,map_zero])
  apply not_dvd_of_top w
  · simpa [fh.eq_top hne] using on_h
  · simpa [(lead_numerator fh).eq_top nn] using off_num

#print axioms cubic_divisibility_obstruction
end QuinticTop
