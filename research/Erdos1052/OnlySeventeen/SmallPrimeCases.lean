import SeedBad

/-! Small binary exponents and the forced factor 257 in the order-eight seed. -/
namespace PrimeCore
open Finset CoreTwoFive

theorem excluded_three_ten {a q f : ℕ} {S : Finset ℕ} (h : Kernel a q f S) :
    a≠3 ∧ a≠10 := by
  constructor <;> rintro rfl
  · have e := ledger_three h
    have v : val 3 (2^3+1)=2 := by decide +kernel
    omega
  · have e := ledger_five h
    have v : val 5 (2^10+1)=2 := by decide +kernel
    omega

/-- A residue-two member has already spent the full three-adic budget, so
every bad terminal equals this member. -/
theorem bad_subset_single {a q f r : ℕ} {S : Finset ℕ} (h : Kernel a q f S)
    (mem : r∈S) (res : r%3=2) : bad q S ⊆ {r} := by
  intro p m
  rw [mem_singleton]
  by_contra ne
  have sp := bad_sub _ _ m
  have spend1 := spend_member (q:=3) (mem_erase.mpr ⟨ne,sp⟩ : p∈S.erase r)
  have add := add_sum_erase S (fun t => val 3 (t+1)) mem
  change val 3 (r+1) + spend 3 (S.erase r) = spend 3 S at add
  have res2 := bad_residue h m
  have a1 : 0<val 3 (r+1) := Nat.prime_three.factorization_pos_of_dvd (by omega) (by omega)
  have a2 : 0<val 3 (p+1) := Nat.prime_three.factorization_pos_of_dvd (by omega) (by omega)
  have e := ledger_three h
  omega

theorem eight_bad_cap {q f : ℕ} {S : Finset ℕ} (h : Kernel 8 q f S) (ne : q≠257) :
    (∏p∈bad q S,cost p) ≤ 1055/1000 := by
  have mem := forced_seed h (by decide +kernel : Nat.Prime 257) (by decide) ne.symm (by decide)
  have sub := bad_subset_single h mem (by decide)
  have bound := prod_le_prod_of_subset_of_one_le sub (f:=cost)
    (fun p m => zero_le_one.trans (cost_one (h.ordinary p (bad_sub _ _ m)).2.1))
    (fun p m _ => by obtain rfl := mem_singleton.mp m; exact cost_one (by decide))
  rw [prod_singleton] at bound
  exact bound.trans (bad_wallet_le_except (by decide) (by decide +kernel) (by decide) (by decide) (by decide))

#print axioms excluded_three_ten
#print axioms eight_bad_cap
end PrimeCore
