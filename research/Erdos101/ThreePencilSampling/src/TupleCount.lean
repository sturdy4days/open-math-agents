import Mathlib

/-!
# Bad extensions of ordered tuples

Separate the first entry from the tail. An already bad tail permits at most
the size of the alphabet in extensions. Every other tail permits at most B
bad extensions.
-/

open Finset
open scoped Classical

namespace OMA.TupleCount

theorem bad_tuple_count {I : Type*} [Fintype I]
    (Q : ∀ n : ℕ, (Fin n → I) → Prop) (m B : ℕ) (hm : 0 < m)
    (empty : ∀ t : Fin 0 → I, ¬ Q 0 t)
    (extensions : ∀ n < m, ∀ t : Fin n → I, ¬ Q n t →
      (univ.filter (fun a : I => Q (n+1) (Fin.cons a t))).card ≤ B) :
    (univ.filter (Q m)).card ≤ m * B * (Fintype.card I)^(m-1) := by
  classical
  let C (n : ℕ) := (univ.filter (Q n)).card
  let d := Fintype.card I
  have step (n : ℕ) (hn : n < m) : C (n+1) ≤ C n * d + d^n * B := by
    let e := Fin.consEquiv (fun _ : Fin (n+1) => I)
    let F := fun t : Fin n → I => (univ.filter (fun a : I => Q (n+1) (Fin.cons a t))).card
    have decomposition : C (n+1) = ∑ t, F t := by
      change (univ.filter (Q (n+1))).card = _
      rw [Finset.card_filter, ← e.sum_comp (fun t => if Q (n+1) t then 1 else 0)]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [F, Finset.card_filter]
      rfl
    have bound : ∀ t, F t ≤ (if Q n t then 1 else 0) * d + B := by
      intro t
      by_cases ht : Q n t
      · have card := card_filter_le univ (fun a : I => Q (n+1) (Fin.cons a t))
        have cap : F t ≤ d := by simpa [F,d] using card
        simpa [ht] using cap.trans (Nat.le_add_right d B)
      · simpa [ht,F] using extensions n hn t ht
    rw [decomposition]
    calc
      _ ≤ ∑ t, ((if Q n t then 1 else 0) * d + B) := sum_le_sum (fun t _ => bound t)
      _ = _ := by
        rw [sum_add_distrib, ← sum_mul, ← Finset.card_filter]
        simp [C,d]
  have zero : C 0 = 0 := by
    simp [C,empty]
  have all (k : ℕ) : k + 1 ≤ m → C (k+1) ≤ (k+1) * B * d^k := by
    induction k with
    | zero =>
      intro _
      simpa [zero] using step 0 hm
    | succ k ih =>
      intro h
      calc
        C (k+1+1) ≤ C (k+1)*d + d^(k+1)*B := step (k+1) (by omega)
        _ ≤ ((k+1)*B*d^k)*d + d^(k+1)*B :=
          Nat.add_le_add_right (Nat.mul_le_mul_right d (ih (by omega))) _
        _ = _ := by rw [pow_succ]; ring
  have h := all (m-1) (by omega)
  simpa only [Nat.sub_add_cancel hm] using h

end OMA.TupleCount
