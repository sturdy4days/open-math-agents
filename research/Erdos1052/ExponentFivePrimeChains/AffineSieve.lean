import Mathlib

/-! Local obstructions for a finite chain with homogeneous multiplier.
The integer recurrence can be evaluated directly in each prime field. -/
namespace AffineSieve

def orbit {R : Type*} [Ring R] (a x : R) : ℕ → R
  | 0 => x
  | j+1 => a * orbit a x j - 1

theorem orbit_one {R : Type*} [Ring R] (x : R) (j : ℕ) :
    orbit 1 x j = x - j := by
  induction j with
  | zero => simp [orbit]
  | succ j ih => simp [orbit,ih,Nat.cast_succ]; abel

theorem orbit_fixed {R : Type*} [Field R] {a : R} (h : a ≠ 1) (j : ℕ) :
    orbit a (a-1)⁻¹ j = (a-1)⁻¹ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [orbit,ih]
    field_simp [sub_ne_zero.mpr h]
    ring

/-- At a single prime the only obstruction is a multiplier congruent to one and
enough vertices to visit every residue. -/
theorem local_iff (p : ℕ) [Fact p.Prime] (a : ZMod p) (r : ℕ) :
    (∃ x : ZMod p, ∀ j<r, orbit a x j ≠ 0) ↔ a ≠ 1 ∨ r<p := by
  have hp := (Fact.out : p.Prime)
  let : NeZero p := ⟨hp.ne_zero⟩
  by_cases ha : a=1
  · subst a
    simp only [ne_eq,not_true_eq_false,false_or,orbit_one,sub_ne_zero]
    constructor
    · rintro ⟨x,h⟩
      by_contra! hr
      have hx := h x.val (lt_of_lt_of_le x.val_lt hr)
      exact hx (ZMod.natCast_zmod_val x).symm
    · intro hr
      refine ⟨(r : ZMod p),?_⟩
      intro j hj heq
      have vals := congrArg ZMod.val heq
      rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt hr,
        Nat.mod_eq_of_lt (hj.trans hr)] at vals
      omega
  · exact ⟨fun _ => Or.inl ha, fun _ =>
      ⟨(a-1)⁻¹,fun j _ => by rw [orbit_fixed ha j]; exact inv_ne_zero (sub_ne_zero.mpr ha)⟩⟩

/-- Each prime admits a translating residue at which all r forms are nonzero. -/
def Admissible (a r : ℕ) : Prop :=
  ∀ (p : ℕ) (_hp : Fact p.Prime), ∃ x : ZMod p, ∀ j<r, orbit (a : ZMod p) x j ≠ 0

theorem admissible_iff (a r : ℕ) (ha : 1≤a) :
    Admissible a r ↔ ∀ p : ℕ, p.Prime → p∣a-1 → r<p := by
  have eqOne (p : ℕ) : ((a : ZMod p)=1) ↔ p∣a-1 := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sub ha,Nat.cast_one,sub_eq_zero]
  constructor
  · intro adm p prime div
    let : Fact p.Prime := ⟨prime⟩
    exact ((local_iff p (a : ZMod p) r).mp (adm p inferInstance)).resolve_left
      (not_not_intro ((eqOne p).mpr div))
  · intro criterion p hp
    let : Fact p.Prime := hp
    apply (local_iff p (a : ZMod p) r).mpr
    by_cases h : (a : ZMod p)=1
    · exact Or.inr (criterion p hp.out ((eqOne p).mp h))
    · exact Or.inl h

#print axioms admissible_iff
end AffineSieve
