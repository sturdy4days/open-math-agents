import OMAStatements.S_oeis_a255401
import Mathlib.Data.Finset.NatDivisors

import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Bits

/-!
# Sixteen divisor ranks in OEIS A255401

Jaroslav Krizek's second conjecture in A255401 proposes eight as the largest
number of divisors of a term. Start with the listed eight-divisor term 9399.
For each divisor d of 9399, the product 255*d has exactly eight binary ones.
The prime 2^28 + 255 exceeds 9399, and every 255*d is below 2^28. Thus
(2^28 + 255)*d has eight more binary ones than d, giving ranks nine to sixteen.
The prime factorization below certifies the full divisor list. The infinitude
conjecture is independent of this counterexample and remains open here.

Source: https://oeis.org/A255401. Registered statement by @Alienchisel.
-/

namespace A255401Lucas

private def binaryPower (a m : ℕ) : List Bool → ℕ × ℕ
  | [] => (0, 1)
  | b :: bs =>
    let (e, r) := binaryPower a m bs
    if b then (e+e+1, (r*r*a) % m) else (e+e, (r*r) % m)

private theorem binaryPower_correct (a m : ℕ) (bs : List Bool) :
    a ^ (binaryPower a m bs).1 ≡ (binaryPower a m bs).2 [MOD m] := by
  induction bs with
  | nil => simpa [binaryPower] using (Nat.ModEq.refl (n:=m) 1)
  | cons b bs ih =>
    generalize he : binaryPower a m bs = v at *
    obtain ⟨e,r⟩ := v
    change a^e ≡ r [MOD m] at ih
    have reduce {u w : ℕ} (h : u ≡ w [MOD m]) : u ≡ w%m [MOD m] := by
      simpa only [Nat.ModEq,Nat.mod_mod] using h
    cases b
    · simpa [binaryPower,he,pow_add] using reduce (ih.mul ih)
    · simpa [binaryPower,he,pow_add] using reduce ((ih.mul ih).mul (Nat.ModEq.refl a))

/-- Recover all prime divisors from a displayed product of certified primes. -/
theorem prime_factors_of_product (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p) :
    ps.prod.primeFactors = ps.toFinset := by
  have pos (l : List ℕ) (h : ∀ p ∈ l, Nat.Prime p) : 0 < l.prod :=
    List.prod_pos (fun x hx => (h x hx).pos)
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have prime := hp p (by simp)
    have hs : ∀ q ∈ ps, Nat.Prime q := fun q h => hp q (List.mem_cons_of_mem p h)
    simp [Nat.primeFactors_mul prime.ne_zero (pos ps hs).ne',prime.primeFactors,ih hs]

def checkPower (a p n : ℕ) (expected : Bool) : Prop :=
  let v := binaryPower a p n.bits
  v.1 = n ∧ decide (v.2 ≡ 1 [MOD p]) = expected

instance (a p n : ℕ) (b : Bool) : Decidable (checkPower a p n b) := by
  unfold checkPower
  infer_instance

/-- A recursively certified factor list for p−1 and a generator witness
certify primality using the ordinary Lucas criterion. -/
theorem lucas_check (p a : ℕ) (ps : List ℕ) (fac : (p-1).primeFactors = ps.toFinset)
    (hp : 1<p) (ha : checkPower a p (p-1) true)
    (hb : ∀ q ∈ ps, checkPower a p ((p-1)/q) false) : Nat.Prime p := by
  apply lucas_primality p (a : ZMod p)
  · obtain ⟨eqn,yes⟩ := ha
    have h := binaryPower_correct a p (p-1).bits
    rw [eqn] at h
    have eq1 := of_decide_eq_true yes
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h.trans eq1)
  · intro q hq dvd
    have mem : q∈ps := List.mem_toFinset.mp (fac ▸ (Nat.mem_primeFactors.mpr ⟨hq,dvd,by omega⟩))
    obtain ⟨eqn,no⟩ := hb q mem
    have h := binaryPower_correct a p ((p-1)/q).bits
    rw [eqn] at h
    intro bad
    have e : a^((p-1)/q) ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using bad)
    exact (of_decide_eq_false no) (h.symm.trans e)

end A255401Lucas

namespace OMA.S_oeis_a255401

private theorem newFactor_prime : Nat.Prime 268435711 := by
  have factors := A255401Lucas.prime_factors_of_product [2, 3, 3, 5, 1543, 1933] (List.forall_mem_cons.mpr ⟨(by decide +kernel : Nat.Prime 2),(List.forall_mem_cons.mpr ⟨(by decide +kernel : Nat.Prime 3),(List.forall_mem_cons.mpr ⟨(by decide +kernel : Nat.Prime 3),(List.forall_mem_cons.mpr ⟨(by decide +kernel : Nat.Prime 5),(List.forall_mem_cons.mpr ⟨(by decide +kernel : Nat.Prime 1543),(List.forall_mem_cons.mpr ⟨(by decide +kernel : Nat.Prime 1933),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
  have value : ([2, 3, 3, 5, 1543, 1933] : List ℕ).prod = 268435711-1 := by decide +kernel
  rw [value] at factors
  exact A255401Lucas.lucas_check 268435711 3 [2, 3, 3, 5, 1543, 1933] factors (by decide) (by decide +kernel) (by decide +kernel)

/-- Complete divisor enumeration by the four prime factors. -/
theorem sixteen_divisors : Nat.divisors 2523027247689 = {1, 3, 13, 39, 241, 723, 3133, 9399, 268435711, 805307133, 3489664243, 10468992729, 64693006351, 194079019053, 841009082563, 2523027247689} := by
  have p₁ : Nat.Prime 3 := by decide +kernel
  have p₂ : Nat.Prime 13 := by decide +kernel
  have p₃ : Nat.Prime 241 := by decide +kernel
  have p₄ : Nat.Prime 268435711 := newFactor_prime
  have factor : 2523027247689 = 3 * 13 * 241 * 268435711 := by decide
  rw [factor, Nat.divisors_mul, Nat.divisors_mul, Nat.divisors_mul,
    p₁.divisors, p₂.divisors, p₃.divisors, p₄.divisors]
  decide +kernel

/-- All sixteen binary weights agree with the divisor ranks. -/
theorem sixteen_ranks : HasDivisorDigitProperty 2523027247689 := by
  unfold HasDivisorDigitProperty
  rw [sixteen_divisors]
  decide +kernel

theorem no_maximum_of_eight :
    ¬ IsGreatest {k : ℕ | ∃ m : ℕ, HasDivisorDigitProperty m ∧ m.divisors.card = k} 8 := by
  intro claim
  have card : (2523027247689 : ℕ).divisors.card = 16 := by
    rw [sixteen_divisors]
    decide +kernel
  have bound : 16 ≤ 8 := claim.2 ⟨2523027247689, sixteen_ranks, card⟩
  omega

end OMA.S_oeis_a255401

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a255401.main) :=
  fun h => OMA.S_oeis_a255401.no_maximum_of_eight h.2
