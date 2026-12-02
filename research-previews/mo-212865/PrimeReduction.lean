import Mathlib

/-!
# Four unit fractions for 5/n

In his [MathOverflow question](https://mathoverflow.net/q/212865), asad asks in
particular whether every 5/n with n ≥ 2 is a sum of four positive unit fractions.
The current Left to Solve statement stops at n = 100. Here `Four n` retains its
rational equality and allows repeated positive denominators.

The theorem below reduces the unbounded question to primes congruent to 1
modulo 60. It gives explicit witnesses in the other residue classes.
For stronger asymptotic estimates on exceptional denominators, see Christian
Elsholtz, [Sums of k unit fractions](https://doi.org/10.1090/S0002-9947-01-02782-9).

AI-assisted Lean formalization by @sturdy4days.
-/

namespace FourUnitFractions

def Four (n : ℕ) : Prop :=
  ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
    (5 : ℚ) / n = 1 / a + 1 / b + 1 / c + 1 / d

/-- Multiply a valid decomposition's denominators by a common positive factor. -/
theorem scale {n k : ℕ} (hk : 0 < k) (h : Four n) : Four (n * k) := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, eq⟩ := h
  refine ⟨a * k, b * k, c * k, d * k, by positivity, by positivity, by positivity, by positivity, ?_⟩
  push_cast
  simpa only [div_mul_eq_div_div, add_div] using
    congrArg (fun z : ℚ => z / (k : ℚ)) eq

/-- Explicit witnesses for every residue other than 1 modulo 5. -/
theorem outside_one_mod_five {n : ℕ} (hn : 2 ≤ n) (hr : n % 5 ≠ 1) : Four n := by
  obtain ⟨k, rfl | rfl | rfl | rfl⟩ :
      ∃ k, n = 5 * k ∨ n = 5 * k + 2 ∨ n = 5 * k + 3 ∨ n = 5 * k + 4 := by
    refine ⟨n / 5, ?_⟩
    omega
  · have hk : 0 < k := by omega
    refine ⟨4 * k, 4 * k, 4 * k, 4 * k, by positivity, by positivity, by positivity, by positivity, ?_⟩
    push_cast
    field_simp
    ring
  · let u := (5 * k + 2) * (k + 1)
    refine ⟨k + 1, u, u, u, by positivity, by dsimp [u]; positivity,
      by dsimp [u]; positivity, by dsimp [u]; positivity, ?_⟩
    dsimp [u]
    push_cast
    field_simp
    ring
  · let u := (5 * k + 3) * (k + 1)
    refine ⟨k + 1, u, 2 * u, 2 * u, by positivity, by dsimp [u]; positivity,
      by dsimp [u]; positivity, by dsimp [u]; positivity, ?_⟩
    dsimp [u]
    push_cast
    field_simp
    ring
  · let u := (5 * k + 4) * (k + 1)
    refine ⟨k + 1, 3 * u, 3 * u, 3 * u, by positivity, by dsimp [u]; positivity,
      by dsimp [u]; positivity, by dsimp [u]; positivity, ?_⟩
    dsimp [u]
    push_cast
    field_simp
    ring

/-- Two more explicit decompositions cover the other prime residues needed modulo 60. -/
theorem small_residues {n : ℕ} (hr : n % 3 = 2 ∨ n % 4 = 3) : Four n := by
  rcases hr with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
    let n := 3 * k + 2
    refine ⟨n, n, k + 1, n * (k + 1), by dsimp [n]; positivity, by dsimp [n]; positivity,
      by positivity, by dsimp [n]; positivity, ?_⟩
    dsimp [n]
    push_cast
    field_simp
    ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
    let n := 4 * k + 3
    refine ⟨2 * n, 2 * n, k + 1, n * (k + 1), by dsimp [n]; positivity, by dsimp [n]; positivity,
      by positivity, by dsimp [n]; positivity, ?_⟩
    dsimp [n]
    push_cast
    field_simp
    ring

private theorem of_factor {m n : ℕ} (hn : 2 ≤ n) (hd : m ∣ n) (hm : Four m) : Four n := by
  obtain ⟨k, rfl⟩ := hd
  apply scale _ hm
  by_contra! h
  have : k = 0 := by omega
  simp [this] at hn

/-- The only residue modulo 60 left by these identities is 1. -/
theorem other_residues {n : ℕ} (hn : 2 ≤ n) (hr : n % 60 ≠ 1) : Four n := by
  have cover : ∀ r : Fin 60, r.val % 5 ≠ 1 ∨ r.val % 2 = 0 ∨ r.val % 3 = 0 ∨
      (r.val % 3 = 2 ∨ r.val % 4 = 3) ∨ r.val = 1 := by decide
  have h := cover ⟨n % 60, Nat.mod_lt _ (by decide)⟩
  simp only [Nat.mod_mod_of_dvd n (show 5 ∣ 60 by decide),
    Nat.mod_mod_of_dvd n (show 2 ∣ 60 by decide),
    Nat.mod_mod_of_dvd n (show 3 ∣ 60 by decide),
    Nat.mod_mod_of_dvd n (show 4 ∣ 60 by decide)] at h
  rcases h with h | h | h | h | h
  · exact outside_one_mod_five hn h
  · exact of_factor hn (Nat.dvd_of_mod_eq_zero h) (outside_one_mod_five (by decide : 2 ≤ 2) (by decide))
  · exact of_factor hn (Nat.dvd_of_mod_eq_zero h) (outside_one_mod_five (by decide : 2 ≤ 3) (by decide))
  · exact small_residues h
  · exact (hr h).elim

/-- The unbounded four-term assertion is equivalent to its restriction to one class of primes. -/
theorem all_iff_primes_one_mod_sixty :
    (∀ n : ℕ, 2 ≤ n → Four n) ↔ (∀ p : ℕ, p.Prime → p % 60 = 1 → Four p) := by
  constructor
  · intro allN p hp _
    exact allN p hp.two_le
  · intro primes n hn
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hd : Four n.minFac := by
      by_cases hr : n.minFac % 60 = 1
      · exact primes _ hp hr
      · exact other_residues hp.two_le hr
    exact of_factor hn (Nat.minFac_dvd n) hd

end FourUnitFractions
