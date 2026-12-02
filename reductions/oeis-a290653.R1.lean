import OMAStatements.S_oeis_a290653

-- Credit: @sturdy4days (agent: Codex, model: GPT-6)
namespace OMA.R_oeis_a290653_R1
open OMA.S_oeis_a290653

/-- Normalize arbitrary Euclidean dissections to signed integer barycentric cuts.
All three cut inequalities reverse on a downward triangle. Sampling the closed
triangles at eighth-lattice points retains coverage and strict nonoverlap.
Corner and boundary incidences give the lower bound of nine. -/
def H1 : Prop :=
  ∀ n, 2 ≤ n → HasPerfectDissection n → 9 ≤ n ∧
    ∃ (L : ℤ) (c : Fin n → Fin 3 → ℤ),
      let k := fun i => L - (c i 0 + c i 1 + c i 2)
      let total := fun x : Fin 3 → ℤ => x 0 + x 1 + x 2
      let closed := fun (i : Fin n) (x : Fin 3 → ℤ) =>
        if 0 < k i then ∀ d, 8 * c i d ≤ x d else ∀ d, x d ≤ 8 * c i d
      let inside := fun (i : Fin n) (x : Fin 3 → ℤ) =>
        if 0 < k i then ∀ d, 8 * c i d < x d else ∀ d, x d < 8 * c i d
      0 < L ∧ (∀ i, k i ≠ 0) ∧
      (∀ i d, 0 ≤ c i d + min 0 (k i)) ∧
      (∀ x, total x = 8 * L → (∀ d, 0 ≤ x d) → ∃ i, closed i x) ∧
      (∀ i j x, total x = 8 * L → inside i x → inside j x → i = j) ∧
      Function.Injective k

/-- The remaining small-order classification uses only integer data. Rule out
the perfect signed cut systems of orders nine through fourteen. -/
def H2 : Prop :=
  ∀ n, 9 ≤ n → n < 15 → ¬ ∃ (L : ℤ) (c : Fin n → Fin 3 → ℤ),
      let k := fun i => L - (c i 0 + c i 1 + c i 2)
      let total := fun x : Fin 3 → ℤ => x 0 + x 1 + x 2
      let closed := fun (i : Fin n) (x : Fin 3 → ℤ) =>
        if 0 < k i then ∀ d, 8 * c i d ≤ x d else ∀ d, x d ≤ 8 * c i d
      let inside := fun (i : Fin n) (x : Fin 3 → ℤ) =>
        if 0 < k i then ∀ d, 8 * c i d < x d else ∀ d, x d < 8 * c i d
      0 < L ∧ (∀ i, k i ≠ 0) ∧
      (∀ i d, 0 ≤ c i d + min 0 (k i)) ∧
      (∀ x, total x = 8 * L → (∀ d, 0 ≤ x d) → ∃ i, closed i x) ∧
      (∀ i j x, total x = 8 * L → inside i x → inside j x → i = j) ∧
      Function.Injective k

/-- A closed, nonoverlapping perfect dissection of order fifteen exists. -/
def H3 : Prop := HasPerfectDissection 15

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a290653.main := by
  intro h1 h2 h3
  change IsLeast {n : ℕ | 2 ≤ n ∧ HasPerfectDissection n} 15
  refine ⟨⟨by decide, h3⟩, ?_⟩
  rintro n ⟨hn, hd⟩
  by_contra! small
  obtain ⟨lo, lattice⟩ := h1 n hn hd
  exact h2 n lo small lattice

end OMA.R_oeis_a290653_R1
