import CubeCounts

/-!
# Recovering the prime from the remaining part of a cubic-residue modulus

For a prime p congruent to one modulo three with gcd(p,r)=1, the registered
equation for p*r has an exact two-variable parametrization. This determines a
unique possible p for each r>1 and imposes divisibility by p+2.
-/

namespace CubeCounts

open OMA.S_oeis_a123365

theorem residual_equation {p r : ℕ} (hp : p.Prime) (hs : p%3=1)
    (cop : p.Coprime r) (pos : 0<r) :
    3*cubes (p*r)=p*r+2 ↔ ∃ u : ℕ, r=(p+2)*u+1 ∧ cubes r=p*u+1 := by
  rw [cubes_mul cop,←Nat.mul_assoc,split_prime_count hp hs]
  constructor
  · intro eq
    let d := r-cubes r
    have size : r=cubes r+d := by dsimp [d]; have := cubes_le pos; omega
    have bal : (p+2)*d+2=2*r := by
      conv at eq => rhs; rw [size]
      nlinarith
    have even : 2∣(p+2)*d := by omega
    have pOdd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    obtain ⟨u,hu⟩ := (Nat.prime_two.dvd_mul.mp even).resolve_left (by omega)
    rw [hu] at bal size
    exact ⟨u,by nlinarith,by nlinarith⟩
  · rintro ⟨u,hr,hc⟩
    rw [hc,hr]; ring

theorem unique_split_prime {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ps : p%3=1) (qs : q%3=1) (cp : p.Coprime r) (cq : q.Coprime r) (h : 1<r)
    (left : 3*cubes (p*r)=p*r+2) (right : 3*cubes (q*r)=q*r+2) : p=q := by
  obtain ⟨u,u₁,u₂⟩ := (residual_equation hp ps cp (by omega)).mp left
  obtain ⟨v,v₁,v₂⟩ := (residual_equation hq qs cq (by omega)).mp right
  have same : u=v := by nlinarith
  subst v
  have pos : 0<u := by
    by_contra! zero
    have zu : u=0 := by omega
    rw [zu,mul_zero,zero_add] at u₁
    omega
  exact Nat.eq_of_mul_eq_mul_right pos (by omega)

end CubeCounts

namespace CubeCounts
open OMA.S_oeis_a123365

private theorem one_small_inert_ratio {p q : ℕ} (q2 : 2≤q) (gap : q+2≤p) :
    p*(q^2-q+1) ≤ (p-1)*q^2 := by
  have one : p-1+1=p := by omega
  have sq : q^2-q+q=q^2 := Nat.sub_add_cancel (Nat.le_self_pow (by decide) _)
  have gap' := Nat.mul_le_mul_right (q-1) gap
  have qsub : q-1+1=q := by omega
  nlinarith [congrArg (p*·) sq, congrArg (·*q^2) one,
    congrArg (p*·) qsub, congrArg ((q+2)*·) qsub]

/-- In any solution containing a split prime p, two distinct inert prime
divisors below p would make the cube density too small. -/
theorem at_most_one_inert_below {n p q r : ℕ} (hn : 0<n)
    (hp : p.Prime) (ps : p%3=1) (pd : p∣n)
    (hq : q.Prime) (qs : q%3=2) (qd : q∣n) (ql : q<p)
    (hr : r.Prime) (rs : r%3=2) (rd : r∣n) (rl : r<p)
    (hit : 3*cubes n=n+2) : q=r := by
  by_contra ne
  have qsq := inert_square_dvd hq qs qd hit
  have rsq := inert_square_dvd hr rs rd hit
  have pq := ((Nat.coprime_primes hp hq).mpr (by omega)).pow_right 2
  have pr := ((Nat.coprime_primes hp hr).mpr (by omega)).pow_right 2
  have qr := (((Nat.coprime_primes hq hr).mpr ne).pow_left 2).pow_right 2
  have cop := Nat.coprime_mul_iff_left.mpr ⟨pr, qr⟩
  have div := cop.mul_dvd_of_dvd_of_dvd (pq.mul_dvd_of_dvd_of_dvd pd qsq) rsq
  apply excludes_divisor hn div _ hit
  rw [cubes_mul cop,cubes_mul pq,← Nat.mul_assoc,← Nat.mul_assoc,
    split_prime_count hp ps,cubes_inert_square hq qs,cubes_inert_square hr rs]
  have u := one_small_inert_ratio hq.two_le (p:=p) (by omega)
  have v := one_small_inert_ratio hr.two_le (p:=p) (by omega)
  have pair := Nat.mul_le_mul u v
  have psub : p-1+1=p := by have := hp.pos; omega
  have base : (p+2)*(p-1)^2 ≤ p^3 := by
    conv_rhs => rw [← psub]
    conv_lhs => lhs; rw [← psub]
    ring_nf
    omega
  have mult := Nat.mul_le_mul_left (p+2) pair
  have tail := Nat.mul_le_mul_right (q^2*r^2) base
  apply Nat.le_of_mul_le_mul_left (c:=p^2) _ (pow_pos hp.pos _)
  calc
    p^2*((p+2)*(q^2-q+1)*(r^2-r+1)) = (p+2)*((p*(q^2-q+1))*(p*(r^2-r+1))) := by ring
    _ ≤ _ := mult
    _ = ((p+2)*(p-1)^2)*(q^2*r^2) := by ring
    _ ≤ _ := tail
    _ = _ := by ring

end CubeCounts

#print axioms CubeCounts.residual_equation
#print axioms CubeCounts.unique_split_prime
#print axioms CubeCounts.at_most_one_inert_below
