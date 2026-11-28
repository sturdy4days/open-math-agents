import Mathlib

/-!
# Eight rule codes identified by their first nine half-axis readings

Robert Price's sequence A277798 (2016) records true and false states as
decimal digits along the nonnegative x-axis of a square-grid automaton.
Price listed eight rules yielding the sequence. Colin Barker conjectured
its closed form, recurrence and generating function. We prove the list is
exhaustive among the 1024 five-cell von Neumann outer-totalistic rules.
Equality of readings in stages 0 through 8 already forces agreement at
every stage and every lattice site. Rule 49 agrees through stage 7.

The definitions of `cell` and `a` below reproduce Clément Trecourt's
formalization of A277798 in open-math-agents PR 17004. Javier Leguina
proved the rule-1 two-cycle for the related entries A277797 and A277800
in PRs 23140 and 23131. We characterize the entire eight-rule family and
use nine individual cell observations to prove the sharp half-axis bound.

OEIS source: https://oeis.org/A277798
Lean statement: https://github.com/lefttosolve2/open-math-agents/pull/17004
Related proofs: https://github.com/lefttosolve2/open-math-agents/pull/23140
and https://github.com/lefttosolve2/open-math-agents/pull/23131
-/

namespace OMA.S_oeis_a277798

/-- `cell code t i j` is the value of the cell at `(i, j)` after `t` steps of the two-dimensional
outer totalistic cellular automaton with Wolfram code `code` on the 5-celled von Neumann
neighbourhood, starting from a single ON cell at `(0, 0)` on an all-OFF background: the new value
of a cell is bit number `c + 2 * s` of `code`, where `c` is its old value and `s` is the number of
ON cells among its four neighbours. -/
def cell (code : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

/-- A277798(n): the number whose decimal digits (each 0 or 1), from most to least significant, are the states after n steps of the cells (0, 0), (1, 0), ..., (n, 0). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if cell 1 n k 0 then (10 : ℤ) ^ (n - k) else 0

end OMA.S_oeis_a277798

namespace OMA.S_oeis_a277798.RuleOne

def single (x y : ℤ) : Bool := decide (x = 0 ∧ y = 0)

def exterior (x y : ℤ) : Bool := decide (1 < x.natAbs + y.natAbs)

/-- The ten possible inputs to an outer-totalistic rule. -/
def index (f : ℤ → ℤ → Bool) (x y : ℤ) : ℕ :=
  (f x y).toNat + 2 * ((f (x + 1) y).toNat + (f (x - 1) y).toNat +
    (f x (y + 1)).toNat + (f x (y - 1)).toNat)

/-- A full orbit starting from a single live cell, alternating with
the complement of the five-cell cross about that cell. -/
def crossOrbit (c : ℕ) : Prop :=
  (∀ k x y, cell c (2 * k) x y = single x y) ∧
  (∀ k x y, cell c (2 * k + 1) x y = exterior x y)

private abbrev accepts (j : ℕ) (b : Bool) : Prop :=
  (j = 0 ∧ b = true) ∨ (j ∈ ([1, 2, 5, 6, 7, 9] : List ℕ) ∧ b = false)

private theorem local_indices (x y : ℤ) :
    accepts (index single x y) (exterior x y) ∧ accepts (index exterior x y) (single x y) := by
  have window : ∀ a b : Fin 5,
      let i : ℤ := (a : ℕ) - 2
      let j : ℤ := (b : ℕ) - 2
      accepts (index single i j) (exterior i j) ∧ accepts (index exterior i j) (single i j) := by
    decide +kernel
  by_cases h : -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2
  · let a : Fin 5 := ⟨(x + 2).toNat, by omega⟩
    let b : Fin 5 := ⟨(y + 2).toNat, by omega⟩
    have hx : (a : ℤ) - 2 = x := by dsimp [a]; omega
    have hy : (b : ℤ) - 2 = y := by dsimp [b]; omega
    simpa only [hx, hy] using window a b
  · have far (u v : ℤ) (ha : u < -1 ∨ 1 < u ∨ v < -1 ∨ 1 < v) :
        single u v = false ∧ exterior u v = true := by
      cases u <;> cases v <;> simp_all [single, exterior] <;> omega
    have h0 := far x y (by omega)
    have h1 := far (x + 1) y (by omega)
    have h2 := far (x - 1) y (by omega)
    have h3 := far x (y + 1) (by omega)
    have h4 := far x (y - 1) (by omega)
    simp [index, h0, h1, h2, h3, h4, accepts]

/-- The three unused neighborhood inputs can be chosen independently. -/
def requiredBits (c : ℕ) : Prop :=
  c.testBit 0 = true ∧ ∀ j ∈ ([1, 2, 5, 6, 7, 9] : List ℕ), c.testBit j = false

theorem orbit_iff_requiredBits (c : ℕ) : crossOrbit c ↔ requiredBits c := by
  constructor
  · rintro ⟨even, odd⟩
    have first (x y : ℤ) : c.testBit (index single x y) = exterior x y := odd 0 x y
    have second (x y : ℤ) : c.testBit (index exterior x y) = single x y := by
      have h := even 1 x y
      change c.testBit (index (cell c 1) x y) = single x y at h
      have hh : cell c 1 = exterior := funext fun i => funext fun j => odd 0 i j
      rwa [hh] at h
    refine ⟨first 2 0, ?_⟩
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · exact first 0 0
    · exact first 1 0
    · exact second 1 1
    · exact second 1 0
    · exact second 2 0
    · exact second 3 0
  · intro h
    have applyBits {j b} : accepts j b → c.testBit j = b := by
      rintro (⟨rfl, rfl⟩ | ⟨hj, rfl⟩)
      · exact h.1
      · exact h.2 j hj
    have steps (k : ℕ) :
        cell c (2*k) = single ∧ cell c (2*k+1) = exterior := by
      have toOdd (t : ℕ) (ht : cell c t = single) : cell c (t+1) = exterior := by
        funext x y
        change c.testBit (index (cell c t) x y) = exterior x y
        rw [ht]
        exact applyBits (local_indices x y).1
      have toEven (t : ℕ) (ht : cell c t = exterior) : cell c (t+1) = single := by
        funext x y
        change c.testBit (index (cell c t) x y) = single x y
        rw [ht]
        exact applyBits (local_indices x y).2
      induction k with
      | zero => exact ⟨rfl, toOdd 0 rfl⟩
      | succ k ih =>
        have he : cell c (2*(k+1)) = single := by
          rw [show 2*(k+1) = (2*k+1)+1 by omega]
          exact toEven _ ih.2
        exact ⟨he, toOdd _ he⟩
    exact ⟨fun k x y => congrFun (congrFun (steps k).1 x) y,
      fun k x y => congrFun (congrFun (steps k).2 x) y⟩

/-- Exactly eight of the 1024 von Neumann outer-totalistic rule codes have this orbit. -/
theorem crossOrbit_iff {c : ℕ} (hc : c < 1024) :
    crossOrbit c ↔ c ∈ ([1, 9, 17, 25, 257, 265, 273, 281] : List ℕ) := by
  rw [orbit_iff_requiredBits]
  have test : ∀ j : Fin 1024,
      ((j : ℕ).testBit 0 = true ∧ ∀ k ∈ ([1, 2, 5, 6, 7, 9] : List ℕ),
        (j : ℕ).testBit k = false) ↔ (j : ℕ) ∈ ([1, 9, 17, 25, 257, 265, 273, 281] : List ℕ) := by
    decide +kernel
  exact test ⟨c, hc⟩

theorem even_state (k : ℕ) (i j : ℤ) :
    cell 1 (2*k) i j = decide (i=0 ∧ j=0) :=
  ((crossOrbit_iff (c:=1) (by decide)).2 (by decide)).1 k i j

theorem odd_state (k : ℕ) (i j : ℤ) :
    cell 1 (2*k+1) i j = decide (1 < i.natAbs+j.natAbs) :=
  ((crossOrbit_iff (c:=1) (by decide)).2 (by decide)).2 k i j

end OMA.S_oeis_a277798.RuleOne

namespace OMA.S_oeis_a277798.RuleOne

/-- Read the half-axis from the origin outward as decimal digits, including leading zeros. -/
def axisValue (c n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if cell c n (k : ℤ) 0 then (10 : ℤ) ^ (n - k) else 0

theorem axisValue_one (n : ℕ) : axisValue 1 n = a n := rfl

private def prefixValue (bits : ℕ → Bool) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if bits k then (10 : ℤ) ^ (n - k) else 0

private theorem prefixValue_succ (bits : ℕ → Bool) (n : ℕ) :
    prefixValue bits (n + 1) = 10 * prefixValue bits n + (if bits (n + 1) then 1 else 0) := by
  unfold prefixValue
  rw [Finset.sum_range_succ, Finset.mul_sum]
  simp only [Nat.sub_self, pow_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hkn := Finset.mem_range.mp hk
  rw [show n + 1 - k = n - k + 1 by omega, pow_succ]
  split <;> simp [mul_comm]

private theorem split_digit (x y : ℤ) (b c : Bool)
    (h : 10 * x + (if b then 1 else 0) = 10 * y + (if c then 1 else 0)) :
    x = y ∧ b = c := by
  cases b <;> cases c <;> simp_all <;> omega

private theorem prefixValue_injective (f g : ℕ → Bool) (n : ℕ)
    (h : prefixValue f n = prefixValue g n) : ∀ k ≤ n, f k = g k := by
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    exact (split_digit 0 0 (f 0) (g 0) (by
      simpa only [prefixValue, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        Nat.sub_self, pow_zero, mul_zero] using h)).2
  | succ n ih =>
    rw [prefixValue_succ, prefixValue_succ] at h
    obtain ⟨hprev, hlast⟩ := split_digit _ _ _ _ h
    intro k hk
    obtain hkn | rfl := Nat.lt_or_eq_of_le hk
    · exact ih hprev k (by omega)
    · exact hlast

/-- Comparing two half-axis readings at the same stage compares every displayed cell. -/
theorem axisValue_eq_iff (c d n : ℕ) :
    axisValue c n = axisValue d n ↔ ∀ k ≤ n, cell c n (k : ℤ) 0 = cell d n (k : ℤ) 0 := by
  constructor
  · exact prefixValue_injective (fun k => cell c n (k : ℤ) 0) (fun k => cell d n (k : ℤ) 0) n
  · intro h
    apply Finset.sum_congr rfl
    intro k hk
    rw [h k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]

end OMA.S_oeis_a277798.RuleOne

namespace OMA.S_oeis_a277798.RuleOne

/-- The ordered observations suffice to discriminate the eight rules among all
ten-bit rules. Each pair consists of a time and a displayed coordinate. -/
private def samples : List (ℕ × ℕ) :=
  [(1,0), (1,1), (2,0), (2,1), (2,2), (3,2), (4,2), (7,3), (8,3)]

set_option maxHeartbeats 3000000 in
private theorem discriminate : ∀ c : Fin 1024,
    (samples.all fun p => cell c p.1 p.2 0 == cell 1 p.1 p.2 0) = true →
    c.val ∈ ([1, 9, 17, 25, 257, 265, 273, 281] : List ℕ) := by
  decide +kernel

theorem reading_of_orbit {c : ℕ} (h : crossOrbit c) (t : ℕ) : axisValue c t = a t := by
  apply (axisValue_eq_iff c 1 t).2
  intro k _
  obtain he | ho := Nat.even_or_odd t
  · obtain ⟨j,hj⟩ := he
    have ht : t = 2*j := by omega
    rw [ht, h.1, even_state]
    rfl
  · obtain ⟨j,hj⟩ := ho
    rw [hj, h.2, odd_state]
    rfl

/-- The first nine readings identify precisely the eight rules listed by Robert Price. -/
theorem axis_through_eight_iff {c : ℕ} (hc : c < 1024) :
    (∀ t ≤ 8, axisValue c t = a t) ↔
      c ∈ ([1, 9, 17, 25, 257, 265, 273, 281] : List ℕ) := by
  constructor
  · intro h
    apply discriminate ⟨c,hc⟩
    apply List.all_eq_true.mpr
    intro p hp
    have valid : ∀ p ∈ samples, p.1 ≤ 8 ∧ p.2 ≤ p.1 := by decide
    obtain ⟨ht, hx⟩ := valid p hp
    exact beq_iff_eq.mpr ((axisValue_eq_iff c 1 p.1).1 (h p.1 ht) p.2 hx)
  · intro h t _
    exact reading_of_orbit ((crossOrbit_iff hc).2 h) t

/-- Agreement with A277798 on the displayed half-axis determines the whole-plane orbit
within the class of ten-bit outer-totalistic rules. -/
theorem axis_all_iff {c : ℕ} (hc : c < 1024) :
    (∀ t, axisValue c t = a t) ↔ crossOrbit c := by
  constructor
  · exact fun h => (crossOrbit_iff hc).2 ((axis_through_eight_iff hc).1 fun t _ => h t)
  · exact reading_of_orbit

/-- Stage eight is essential. The first disagreement for rule 49 is the digit at x=3. -/
theorem seven_insufficient :
    (∀ t ≤ 7, axisValue 49 t = a t) ∧
      axisValue 49 8 = 100100000 ∧ a 8 = 100000000 := by
  constructor
  · have same : ∀ t : Fin 8, ∀ k : Fin (t.val + 1),
        cell 49 t.val k.val 0 = cell 1 t.val k.val 0 := by decide +kernel
    intro t ht
    apply (axisValue_eq_iff 49 1 t).2
    intro k hk
    exact same ⟨t, by omega⟩ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (t+1))
  · decide +kernel

end OMA.S_oeis_a277798.RuleOne
