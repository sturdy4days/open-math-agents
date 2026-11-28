import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-! A nonzero mixed-derivative witness on the complete homogeneous cubic. -/

namespace CompleteCubic
noncomputable section

open MvPolynomial

abbrev Poly := MvPolynomial (Fin 3) ℂ

def H : Poly :=
  let x := (X 0 : Poly)
  let y := (X 1 : Poly)
  let z := (X 2 : Poly)
  x^3 + y^3 + z^3 + x^2*y + x^2*z + y^2*x + y^2*z + z^2*x + z^2*y + x*y*z

def Hx : Poly := pderiv 0 H
def Hy : Poly := pderiv 1 H
def Hz : Poly := pderiv 2 H

def Tx (f : Poly) : Poly := Hz * pderiv 0 f - Hx * pderiv 2 f
def Ty (f : Poly) : Poly := Hz * pderiv 1 f - Hy * pderiv 2 f

def N : Poly := Hy * Tx Hx - Hx * Tx Hy
def D : Poly := Hz * Hx * Hy
def P : Poly := D * Ty N - N * Ty D

def atPoint : Poly →+* ℂ := eval (fun j => if j=0 then 1 else if j=1 then Complex.I else 0)

@[local simp] private theorem f01 : (0 : Fin 3) ≠ 1 := by decide
@[local simp] private theorem f02 : (0 : Fin 3) ≠ 2 := by decide
@[local simp] private theorem f10 : (1 : Fin 3) ≠ 0 := by decide
@[local simp] private theorem f12 : (1 : Fin 3) ≠ 2 := by decide
@[local simp] private theorem f20 : (2 : Fin 3) ≠ 0 := by decide
@[local simp] private theorem f21 : (2 : Fin 3) ≠ 1 := by decide

@[local simp] private lemma deriv_two (i : Fin 3) : pderiv i (2 : Poly) = 0 := by
  rw [show (2:Poly) = 1+1 by norm_num, map_add, pderiv_one, zero_add]

private lemma eval_h : atPoint H = 0 := by
  norm_num [atPoint, H, Complex.ext_iff, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, pow_succ]

private lemma eval_n : atPoint N = 0 := by
  norm_num [atPoint, N, Tx, Hx, Hy, Hz, H, pderiv_mul, Pi.single_apply, pderiv_one,
    Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, pow_succ]

private lemma eval_d : atPoint D = -8*Complex.I := by
  norm_num [atPoint, D, Hx, Hy, Hz, H, pderiv_mul, Pi.single_apply, pderiv_one,
    Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, pow_succ]

private lemma eval_ty_n : atPoint (Ty N) = -40 := by
  norm_num [atPoint, Ty, N, Tx, Hx, Hy, Hz, H, pderiv_mul, Pi.single_apply, pderiv_one,
    Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, pow_succ]

theorem witness : atPoint H = 0 ∧ atPoint N = 0 ∧ atPoint D = -8*Complex.I ∧
    atPoint (Ty N) = -40 ∧ atPoint P = 320*Complex.I := by
  refine ⟨eval_h, eval_n, eval_d, eval_ty_n, ?_⟩
  rw [P, map_sub, map_mul, map_mul, eval_n, eval_d, eval_ty_n]
  ring

theorem not_dvd : ¬ H ∣ P := by
  intro div
  have image := map_dvd atPoint div
  have eq := witness.2.2.2.2
  rw [eval_h, eq, zero_dvd_iff] at image
  exact (mul_ne_zero (by norm_num : (320:ℂ) ≠ 0) Complex.I_ne_zero) image

#print axioms witness
#print axioms not_dvd

end
end CompleteCubic
