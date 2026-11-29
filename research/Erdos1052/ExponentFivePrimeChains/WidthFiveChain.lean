import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Bits

/-! Kernel-checked Lucas witnesses. The generic certificate verifier is reused from the ThreeFree17 arithmetic archive. -/
namespace WidthFiveChain.Lucas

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

end WidthFiveChain.Lucas

namespace WidthFiveChain

private theorem prime_from_factors (p a : ℕ) (f : List ℕ)
    (fac : f.prod = p-1) (primes : ∀ q ∈ f, Nat.Prime q)
    (hp : 1<p) (full : Lucas.checkPower a p (p-1) true)
    (proper : ∀ q ∈ f, Lucas.checkPower a p ((p-1)/q) false) : Nat.Prime p := by
  apply Lucas.lucas_check p a f _ hp full proper
  rw [←fac]
  exact Lucas.prime_factors_of_product _ primes

private theorem prime2 : Nat.Prime 2 := by
  decide +kernel

private theorem prime3 : Nat.Prime 3 := by
  decide +kernel

private theorem prime5 : Nat.Prime 5 := by
  decide +kernel

private theorem prime7 : Nat.Prime 7 := by
  decide +kernel

private theorem prime11 : Nat.Prime 11 := by
  decide +kernel

private theorem prime13 : Nat.Prime 13 := by
  decide +kernel

private theorem prime17 : Nat.Prime 17 := by
  decide +kernel

private theorem prime19 : Nat.Prime 19 := by
  decide +kernel

private theorem prime23 : Nat.Prime 23 := by
  decide +kernel

private theorem prime29 : Nat.Prime 29 := by
  decide +kernel

private theorem prime31 : Nat.Prime 31 := by
  decide +kernel

private theorem prime37 : Nat.Prime 37 := by
  decide +kernel

private theorem prime41 : Nat.Prime 41 := by
  decide +kernel

private theorem prime43 : Nat.Prime 43 := by
  decide +kernel

private theorem prime47 : Nat.Prime 47 := by
  decide +kernel

private theorem prime53 : Nat.Prime 53 := by
  decide +kernel

private theorem prime59 : Nat.Prime 59 := by
  decide +kernel

private theorem prime61 : Nat.Prime 61 := by
  decide +kernel

private theorem prime67 : Nat.Prime 67 := by
  decide +kernel

private theorem prime73 : Nat.Prime 73 := by
  decide +kernel

private theorem prime79 : Nat.Prime 79 := by
  decide +kernel

private theorem prime83 : Nat.Prime 83 := by
  decide +kernel

private theorem prime89 : Nat.Prime 89 := by
  decide +kernel

private theorem prime97 : Nat.Prime 97 := by
  decide +kernel

private theorem prime109 : Nat.Prime 109 := by
  decide +kernel

private theorem prime137 : Nat.Prime 137 := by
  decide +kernel

private theorem prime163 : Nat.Prime 163 := by
  decide +kernel

private theorem prime179 : Nat.Prime 179 := by
  decide +kernel

private theorem prime197 : Nat.Prime 197 := by
  decide +kernel

private theorem prime271 : Nat.Prime 271 := by
  decide +kernel

private theorem prime281 : Nat.Prime 281 := by
  decide +kernel

private theorem prime337 : Nat.Prime 337 := by
  decide +kernel

private theorem prime347 : Nat.Prime 347 := by
  decide +kernel

private theorem prime421 : Nat.Prime 421 := by
  decide +kernel

private theorem prime443 : Nat.Prime 443 := by
  decide +kernel

private theorem prime547 : Nat.Prime 547 := by
  decide +kernel

private theorem prime641 : Nat.Prime 641 := by
  decide +kernel

private theorem prime677 : Nat.Prime 677 := by
  decide +kernel

private theorem prime733 : Nat.Prime 733 := by
  decide +kernel

private theorem prime757 : Nat.Prime 757 := by
  decide +kernel

private theorem prime769 : Nat.Prime 769 := by
  decide +kernel

private theorem prime773 : Nat.Prime 773 := by
  decide +kernel

private theorem prime883 : Nat.Prime 883 := by
  decide +kernel

private theorem prime1283 : Nat.Prime 1283 := by
  decide +kernel

private theorem prime1669 : Nat.Prime 1669 := by
  decide +kernel

private theorem prime2029 : Nat.Prime 2029 := by
  apply prime_from_factors 2029 2 [2, 2, 3, 13, 13]
  · decide +kernel
  · simp [prime2, prime3, prime13]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime2861 : Nat.Prime 2861 := by
  apply prime_from_factors 2861 2 [2, 2, 5, 11, 13]
  · decide +kernel
  · simp [prime2, prime5, prime11, prime13]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime3847 : Nat.Prime 3847 := by
  apply prime_from_factors 3847 5 [2, 3, 641]
  · decide +kernel
  · simp [prime2, prime3, prime641]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime6247 : Nat.Prime 6247 := by
  apply prime_from_factors 6247 5 [2, 3, 3, 347]
  · decide +kernel
  · simp [prime2, prime3, prime347]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime7867 : Nat.Prime 7867 := by
  apply prime_from_factors 7867 3 [2, 3, 3, 19, 23]
  · decide +kernel
  · simp [prime2, prime3, prime19, prime23]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime7907 : Nat.Prime 7907 := by
  apply prime_from_factors 7907 2 [2, 59, 67]
  · decide +kernel
  · simp [prime2, prime59, prime67]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime9479 : Nat.Prime 9479 := by
  apply prime_from_factors 9479 7 [2, 7, 677]
  · decide +kernel
  · simp [prime2, prime7, prime677]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime15391 : Nat.Prime 15391 := by
  apply prime_from_factors 15391 12 [2, 3, 3, 3, 3, 5, 19]
  · decide +kernel
  · simp [prime2, prime3, prime5, prime19]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime23071 : Nat.Prime 23071 := by
  apply prime_from_factors 23071 3 [2, 3, 5, 769]
  · decide +kernel
  · simp [prime2, prime3, prime5, prime769]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime24989 : Nat.Prime 24989 := by
  apply prime_from_factors 24989 2 [2, 2, 6247]
  · decide +kernel
  · simp [prime2, prime6247]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime28081 : Nat.Prime 28081 := by
  apply prime_from_factors 28081 19 [2, 2, 2, 2, 3, 3, 3, 5, 13]
  · decide +kernel
  · simp [prime2, prime3, prime5, prime13]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime30781 : Nat.Prime 30781 := by
  apply prime_from_factors 30781 2 [2, 2, 3, 3, 3, 3, 5, 19]
  · decide +kernel
  · simp [prime2, prime3, prime5, prime19]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime32309 : Nat.Prime 32309 := by
  apply prime_from_factors 32309 2 [2, 2, 41, 197]
  · decide +kernel
  · simp [prime2, prime41, prime197]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime36523 : Nat.Prime 36523 := by
  apply prime_from_factors 36523 2 [2, 3, 3, 2029]
  · decide +kernel
  · simp [prime2, prime3, prime2029]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime69247 : Nat.Prime 69247 := by
  apply prime_from_factors 69247 3 [2, 3, 3, 3847]
  · decide +kernel
  · simp [prime2, prime3, prime3847]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime117839 : Nat.Prime 117839 := by
  apply prime_from_factors 117839 7 [2, 7, 19, 443]
  · decide +kernel
  · simp [prime2, prime7, prime19, prime443]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime143107 : Nat.Prime 143107 := by
  apply prime_from_factors 143107 3 [2, 3, 17, 23, 61]
  · decide +kernel
  · simp [prime2, prime3, prime17, prime23, prime61]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime225809 : Nat.Prime 225809 := by
  apply prime_from_factors 225809 3 [2, 2, 2, 2, 11, 1283]
  · decide +kernel
  · simp [prime2, prime11, prime1283]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime236407 : Nat.Prime 236407 := by
  apply prime_from_factors 236407 3 [2, 3, 31, 31, 41]
  · decide +kernel
  · simp [prime2, prime3, prime31, prime41]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime246247 : Nat.Prime 246247 := by
  apply prime_from_factors 246247 3 [2, 3, 7, 11, 13, 41]
  · decide +kernel
  · simp [prime2, prime3, prime7, prime11, prime13, prime41]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime417811 : Nat.Prime 417811 := by
  apply prime_from_factors 417811 2 [2, 3, 5, 19, 733]
  · decide +kernel
  · simp [prime2, prime3, prime5, prime19, prime733]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime820411 : Nat.Prime 820411 := by
  apply prime_from_factors 820411 3 [2, 3, 5, 23, 29, 41]
  · decide +kernel
  · simp [prime2, prime3, prime5, prime23, prime29, prime41]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime1532143 : Nat.Prime 1532143 := by
  apply prime_from_factors 1532143 3 [2, 3, 3, 3, 17, 1669]
  · decide +kernel
  · simp [prime2, prime3, prime17, prime1669]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime4068343 : Nat.Prime 4068343 := by
  apply prime_from_factors 4068343 5 [2, 3, 3, 79, 2861]
  · decide +kernel
  · simp [prime2, prime3, prime79, prime2861]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime12325967 : Nat.Prime 12325967 := by
  apply prime_from_factors 12325967 5 [2, 89, 69247]
  · decide +kernel
  · simp [prime2, prime89, prime69247]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime18222277 : Nat.Prime 18222277 := by
  apply prime_from_factors 18222277 2 [2, 2, 3, 47, 32309]
  · decide +kernel
  · simp [prime2, prime3, prime47, prime32309]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime25059143 : Nat.Prime 25059143 := by
  apply prime_from_factors 25059143 5 [2, 53, 236407]
  · decide +kernel
  · simp [prime2, prime53, prime236407]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime41891287 : Nat.Prime 41891287 := by
  apply prime_from_factors 41891287 3 [2, 3, 883, 7907]
  · decide +kernel
  · simp [prime2, prime3, prime883, prime7907]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime98607737 : Nat.Prime 98607737 := by
  apply prime_from_factors 98607737 3 [2, 2, 2, 12325967]
  · decide +kernel
  · simp [prime2, prime12325967]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime3805066219 : Nat.Prime 3805066219 := by
  apply prime_from_factors 3805066219 2 [2, 3, 773, 820411]
  · decide +kernel
  · simp [prime2, prime3, prime773, prime820411]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime5174932297 : Nat.Prime 5174932297 := by
  apply prime_from_factors 5174932297 7 [2, 2, 2, 3, 53, 4068343]
  · decide +kernel
  · simp [prime2, prime3, prime53, prime4068343]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime7641345559 : Nat.Prime 7641345559 := by
  apply prime_from_factors 7641345559 6 [2, 3, 7, 11, 19, 31, 28081]
  · decide +kernel
  · simp [prime2, prime3, prime7, prime11, prime19, prime31, prime28081]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime121287475711 : Nat.Prime 121287475711 := by
  apply prime_from_factors 121287475711 15 [2, 3, 3, 3, 5, 43, 73, 143107]
  · decide +kernel
  · simp [prime2, prime3, prime5, prime43, prime73, prime143107]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime391570387601 : Nat.Prime 391570387601 := by
  apply prime_from_factors 391570387601 3 [2, 2, 2, 2, 5, 5, 7, 7, 547, 36523]
  · decide +kernel
  · simp [prime2, prime5, prime7, prime547, prime36523]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime3881199222751 : Nat.Prime 3881199222751 := by
  apply prime_from_factors 3881199222751 6 [2, 3, 5, 5, 5, 5174932297]
  · decide +kernel
  · simp [prime2, prime3, prime5, prime5174932297]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime10190635907941 : Nat.Prime 10190635907941 := by
  apply prime_from_factors 10190635907941 6 [2, 2, 3, 3, 5, 179, 757, 417811]
  · decide +kernel
  · simp [prime2, prime3, prime5, prime179, prime757, prime417811]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime10314609580787 : Nat.Prime 10314609580787 := by
  apply prime_from_factors 10314609580787 7 [2, 7, 271, 23071, 117839]
  · decide +kernel
  · simp [prime2, prime7, prime271, prime23071, prime117839]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime49337868837727 : Nat.Prime 49337868837727 := by
  apply prime_from_factors 49337868837727 3 [2, 3, 3, 7, 391570387601]
  · decide +kernel
  · simp [prime2, prime3, prime7, prime391570387601]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime55396535233357 : Nat.Prime 55396535233357 := by
  apply prime_from_factors 55396535233357 2 [2, 2, 3, 3, 109, 337, 41891287]
  · decide +kernel
  · simp [prime2, prime3, prime109, prime337, prime41891287]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime124198375128031 : Nat.Prime 124198375128031 := by
  apply prime_from_factors 124198375128031 6 [2, 3, 3, 5, 7, 7867, 25059143]
  · decide +kernel
  · simp [prime2, prime3, prime5, prime7, prime7867, prime25059143]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime381899168347703 : Nat.Prime 381899168347703 := by
  apply prime_from_factors 381899168347703 5 [2, 24989, 7641345559]
  · decide +kernel
  · simp [prime2, prime24989, prime7641345559]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime3974348004096991 : Nat.Prime 3974348004096991 := by
  apply prime_from_factors 3974348004096991 3 [2, 3, 5, 13, 10190635907941]
  · decide +kernel
  · simp [prime2, prime3, prime5, prime13, prime10190635907941]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime127179136131103711 : Nat.Prime 127179136131103711 := by
  apply prime_from_factors 127179136131103711 6 [2, 3, 3, 5, 137, 10314609580787]
  · decide +kernel
  · simp [prime2, prime3, prime5, prime137, prime10314609580787]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime469541032637933933 : Nat.Prime 469541032637933933 := by
  apply prime_from_factors 469541032637933933 2 [2, 2, 13, 163, 55396535233357]
  · decide +kernel
  · simp [prime2, prime13, prime163, prime55396535233357]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime939082065275867867 : Nat.Prime 939082065275867867 := by
  apply prime_from_factors 939082065275867867 2 [2, 469541032637933933]
  · decide +kernel
  · simp [prime2, prime469541032637933933]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime4069732356195318751 : Nat.Prime 4069732356195318751 := by
  apply prime_from_factors 4069732356195318751 19 [2, 3, 5, 5, 5, 5, 5, 7, 29, 281, 3805066219]
  · decide +kernel
  · simp [prime2, prime3, prime5, prime7, prime29, prime281, prime3805066219]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime130231435398250200031 : Nat.Prime 130231435398250200031 := by
  apply prime_from_factors 130231435398250200031 12 [2, 3, 3, 3, 3, 5, 421, 381899168347703]
  · decide +kernel
  · simp [prime2, prime3, prime5, prime421, prime381899168347703]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime4167405932744006400991 : Nat.Prime 4167405932744006400991 := by
  apply prime_from_factors 4167405932744006400991 3 [2, 3, 5, 97, 9479, 1532143, 98607737]
  · decide +kernel
  · simp [prime2, prime3, prime5, prime97, prime9479, prime1532143, prime98607737]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime133356989847808204831711 : Nat.Prime 133356989847808204831711 := by
  apply prime_from_factors 133356989847808204831711 3 [2, 3, 3, 5, 7, 19, 225809, 49337868837727]
  · decide +kernel
  · simp [prime2, prime3, prime5, prime7, prime19, prime225809, prime49337868837727]
  · decide
  · decide +kernel
  · decide +kernel

private theorem prime4267423675129862554614751 : Nat.Prime 4267423675129862554614751 := by
  apply prime_from_factors 4267423675129862554614751 6 [2, 3, 5, 5, 5, 73, 83, 939082065275867867]
  · decide +kernel
  · simp [prime2, prime3, prime5, prime73, prime83, prime939082065275867867]
  · decide
  · decide +kernel
  · decide +kernel

/-- The explicit vertices, in order from smallest to largest. -/
def vertices : List ℕ :=
  [121287475711,
   3881199222751,
   124198375128031,
   3974348004096991,
   127179136131103711,
   4069732356195318751,
   130231435398250200031,
   4167405932744006400991,
   133356989847808204831711,
   4267423675129862554614751]

/-- Every vertex is prime, and consecutive vertices obey the width-five recurrence. -/
theorem width_five_chain :
    vertices.length = 10 ∧
    (∀ x ∈ vertices, Nat.Prime x) ∧
    (∀ j : Fin (vertices.length - 1), vertices[j.val + 1]! + 1 = 32 * vertices[j.val]!) ∧
    (∀ x ∈ vertices, x % 12 = 7) ∧
    vertices.head! % 96 = 31 ∧
    (∀ x ∈ vertices.tail, x % 96 = 31) := by
  refine ⟨rfl, ?_, by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩
  simp [vertices, prime121287475711, prime3881199222751, prime124198375128031, prime3974348004096991, prime127179136131103711, prime4069732356195318751, prime130231435398250200031, prime4167405932744006400991, prime133356989847808204831711, prime4267423675129862554614751]

theorem all_vertices_mod_96 : ∀ x ∈ vertices, x % 96 = 31 := by
  decide +kernel

/-- Factorization of the first shift. Subsequent shifts are 32 times the preceding prime. -/
theorem first_shift :
    vertices.head! + 1 = 2^9 * 13 * 18222277 ∧
    (∀ x ∈ ([13, 18222277] : List ℕ), Nat.Prime x) := by
  exact ⟨by rfl, by simp [prime13, prime18222277]⟩

/-- The shifted-prime path below the first vertex has two separate collisions.
Both the first vertex and 15391 supply 13; both 18222277 and 15391 supply 37. -/
theorem closure_collisions :
    (∀ x ∈ ([13, 37, 18222277, 246247, 30781, 15391] : List ℕ), Nat.Prime x) ∧
    vertices.head! + 1 = 2^9 * 13 * 18222277 ∧
    (18222277 : ℕ) + 1 = 2 * 37 * 246247 ∧
    (246247 : ℕ) + 1 = 8 * 30781 ∧
    (30781 : ℕ) + 1 = 2 * 15391 ∧
    (15391 : ℕ) + 1 = 32 * 13 * 37 := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  simp [prime13, prime37, prime18222277, prime246247, prime30781, prime15391]

#print axioms closure_collisions

end WidthFiveChain

#print axioms WidthFiveChain.width_five_chain
#print axioms WidthFiveChain.first_shift
