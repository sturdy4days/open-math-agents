import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Algebraic certificates supporting @Jipatsu's quintic-graph calculation.
These do not assert an incidence bound or the unrestricted Erdos 101 claim. -/
namespace Erdos101QuinticAudit

variable {K : Type*} [Field K]

def H (x y z : K) : K :=
  x^3 + y^3 + z^3 + x^2*y + x^2*z + x*y^2 + x*z^2 + y^2*z + y*z^2 + x*y*z

def F (a b x y z : K) : K := H x y z + a*(x+y+z) + b
def P (a b c d t : K) : K := t^5 + a*t^3 + b*t^2 + c*t + d

theorem divided_difference (a b c d x y z : K) :
    (P a b c d x-P a b c d y)*(x-z) -
      (P a b c d x-P a b c d z)*(x-y) =
    (x-y)*(x-z)*(y-z)*F a b x y z := by
  unfold P F H
  ring

def R (u : K) : K := u^3+u^2+u+1
def B (u v : K) : K := 3*u^2*v+u^2+2*u*v+u+v+1

theorem chart_expansion (u v x y : K) :
    H x y (u*x+v*y) =
      R u*x^3 + B u v*x^2*y + B v u*x*y^2 + R v*y^3 := by
  unfold H R B
  ring

def Q (u v : K) : K :=
  -30*u^2*v^2-11*u^2*v-20*u^2+16*u*v^2+18*u*v+15*u-6*v^2+3*v-4
def U (u v : K) : K :=
  90*u*v^3+63*u*v^2+71*u*v+20*u-78*v^3-81*v^2-83*v-15
def V (u : K) : K := 4*u^2-16*u+84

theorem bezout65 (u v : K) :
    B u v*Q u v + R u*U u v + R v*V u = 65 := by
  unfold B Q R U V
  ring

theorem no_chart_roots [CharZero K] (u v : K) :
    ¬ (R u=0 ∧ R v=0 ∧ B u v=0) := by
  rintro ⟨hu,hv,hb⟩
  have h := bezout65 u v
  rw [hu,hv,hb] at h
  norm_num at h

end Erdos101QuinticAudit

#print axioms Erdos101QuinticAudit.divided_difference
#print axioms Erdos101QuinticAudit.chart_expansion
#print axioms Erdos101QuinticAudit.bezout65
#print axioms Erdos101QuinticAudit.no_chart_roots
