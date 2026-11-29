import Mathlib

/-! A degree-eight family on the 2431·18! progression. The eight original
quartic factorizations are due to @NotoriousPyro (desk note 228832).
The substitution 60z = 11y²−1439 creates a ninth split, at j=16. -/
namespace NineSplit

abbrev M : ℕ := 2431 * Nat.factorial 18
def y₀ : ℕ := 79387230139026623
def z₀ : ℕ := 1155427590010242452159113348843733
def t₀ : ℕ := 33133798119359654655480349451028586911068370363923401767530144631545702169306311825315801743529491092341686749
def period : ℕ := 3227386390447631892480000
def y (s : ℕ) := y₀+period*s
def inc (s : ℕ) := 11*s*(2*y₀+period*s)
def z (s : ℕ) := z₀+3456*M*inc s
def t (s : ℕ) := t₀+inc s*(z s+z₀)*(z s^2+1335012915756876923627894174208919139288439439286899469608053374687)
def X (s : ℕ) := M*(t s+1)
def rows : Finset ℕ := {1,2,3,5,7,11,12,15,16}

def factors (j : ℕ) (z y : ℤ) : ℤ×ℤ :=
  match j with
  | 1  => (z^2-361, z^2-241)
  | 2  => (z^2-385, z^2-217)
  | 3  => (z^2-6*z-283, z^2+6*z-283)
  | 5  => (z^2-169, z^2-433)
  | 7  => (z^2-457, z^2-145)
  | 11 => (z^2-12*z-229, z^2+12*z-229)
  | 12 => (z^2-505, z^2-97)
  | 15 => (z^2-529, z^2-73)
  | 16 => (121*y^4-1210*y^3-25608*y^2+191290*y+505871,
           121*y^4+1210*y^3-25608*y^2-191290*y+505871)
  | _  => (0,0)

def scale (j : ℕ) : ℤ := if j=16 then 60^4 * 3456 else 3456

theorem substitution (s : ℕ) : 60*(z s : ℤ)=11*(y s : ℤ)^2-1439 := by
  norm_num [z,y,inc,period,y₀,z₀,M,Nat.factorial]
  ring

theorem quartic (s : ℕ) : (z s : ℤ)^4-602*(z s : ℤ)^2+90457=3456*(X s : ℤ) := by
  norm_num [X,t,z,inc,period,y₀,z₀,t₀,M,Nat.factorial]
  ring

theorem unbounded_parameter (s : ℕ) : s ≤ t s := by
  have i1 : s ≤ 11*s := by omega
  have ypos : 0 < y₀ := by decide
  have zpos : 0 < z₀ := by decide
  have a1 : 0 < 2*y₀+period*s := by omega
  have a2 : 0 < z s+z₀ := by omega
  have h : s ≤ inc s := i1.trans (Nat.le_mul_of_pos_right _ a1)
  apply h.trans
  unfold t
  exact (Nat.le_mul_of_pos_right _ a2).trans
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_add_left _ _))

private theorem ninth_poly (u : ℤ) :
    (11*u^2-1439)^4-602*60^2*(11*u^2-1439)^2+60^4*(90457-3456*16) =
      (121*u^4-1210*u^3-25608*u^2+191290*u+505871)*
      (121*u^4+1210*u^3-25608*u^2-191290*u+505871) := by ring

set_option maxRecDepth 6000 in
/-- All nine shifted values have explicit factorizations on the same unbounded
family, after multiplying by the displayed fixed integer denominator. -/
theorem factor_all (s j : ℕ) (hj : j ∈ rows) :
    scale j * ((X s : ℤ)-j) =
      (factors j (z s) (y s)).1 * (factors j (z s) (y s)).2 := by
  have raw := quartic s
  have ninth :
      60^4*3456*((X s : ℤ)-16) =
      (factors 16 (z s) (y s)).1 * (factors 16 (z s) (y s)).2 := by
    calc
      _ = 60^4*(3456*(X s : ℤ)-3456*16) := by ring
      _ = (60*(z s : ℤ))^4-602*60^2*(60*(z s : ℤ))^2+60^4*(90457-3456*16) := by rw [←raw];ring
      _ = _ := by rw [substitution s]; exact ninth_poly (y s)
  simp only [rows,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with h|h|h|h|h|h|h|h|h <;> subst j
  · change 3456*((X s:ℤ)-1) = ((z s:ℤ)^2-361)*((z s:ℤ)^2-241)
    linear_combination -raw
  · change 3456*((X s:ℤ)-2) = ((z s:ℤ)^2-385)*((z s:ℤ)^2-217)
    linear_combination -raw
  · change 3456*((X s:ℤ)-3) = ((z s:ℤ)^2-6*(z s:ℤ)-283)*((z s:ℤ)^2+6*(z s:ℤ)-283)
    linear_combination -raw
  · change 3456*((X s:ℤ)-5) = ((z s:ℤ)^2-169)*((z s:ℤ)^2-433)
    linear_combination -raw
  · change 3456*((X s:ℤ)-7) = ((z s:ℤ)^2-457)*((z s:ℤ)^2-145)
    linear_combination -raw
  · change 3456*((X s:ℤ)-11) = ((z s:ℤ)^2-12*(z s:ℤ)-229)*((z s:ℤ)^2+12*(z s:ℤ)-229)
    linear_combination -raw
  · change 3456*((X s:ℤ)-12) = ((z s:ℤ)^2-505)*((z s:ℤ)^2-97)
    linear_combination -raw
  · change 3456*((X s:ℤ)-15) = ((z s:ℤ)^2-529)*((z s:ℤ)^2-73)
    linear_combination -raw
  · exact ninth

end NineSplit
#print axioms NineSplit.factor_all
#print axioms NineSplit.unbounded_parameter
