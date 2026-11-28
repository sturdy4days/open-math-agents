import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases

namespace CoreTwoFive
open Finset
structure Kernel (a f : ℕ) (S : Finset ℕ) : Prop where
  ordinary : ∀ p ∈ S, p.Prime ∧ 5 < p
  balance : (2^a+1)*10*(5^f+1)*(∏ p∈S,(p+1)) =
    2^(a+1)*9*5^f*(∏ p∈S,p)

abbrev val (q x : ℕ) := x.factorization q
def spend (q : ℕ) (S : Finset ℕ) := ∑ p∈S,val q (p+1)

theorem ledger {a f q : ℕ} {S : Finset ℕ} (h : Kernel a f S) :
    val q (2^a+1) + val q 10 + val q (5^f+1) + spend q S =
    (a+1)*val q 2 + val q 9 + f*val q 5 + (if q∈S then 1 else 0) := by
  classical
  have nonzero (p) (m : p∈S) : p≠0 := (h.ordinary p m).1.ne_zero
  have ps : (∏ p∈S,p) ≠ 0 := Finset.prod_ne_zero_iff.mpr nonzero
  have ps' : (∏ p∈S,(p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  have count : val q (∏ p∈S,p) = if q∈S then 1 else 0 := by
    unfold val
    rw [Nat.factorization_prod nonzero,Finsupp.finsetSum_apply]
    calc
      _ = ∑ p∈S, if p=q then 1 else 0 := by
        apply sum_congr rfl; intro p hp; rw [(h.ordinary p hp).1.factorization]
        by_cases eq : p=q <;> simp [eq]
      _ = _ := by simp
  have eq := congrArg (fun n : ℕ => n.factorization q) h.balance
  rw [Nat.factorization_mul (by positivity) ps',Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by decide),Nat.factorization_mul (by positivity) ps,
    Nat.factorization_mul (by positivity) (by positivity),Nat.factorization_mul (by positivity) (by decide),
    Nat.factorization_prod (fun p _ => by omega),
    Nat.factorization_pow, Nat.factorization_pow] at eq
  simpa only [val,spend,Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul, count] using eq

theorem small_out {a f q : ℕ} {S : Finset ℕ} (h : Kernel a f S) (hq : q≤5) : q∉S :=
  fun m => (not_lt_of_ge hq) (h.ordinary q m).2

theorem ledger_three {a f : ℕ} {S : Finset ℕ} (h : Kernel a f S) :
    val 3 (2^a+1) + val 3 (5^f+1) + spend 3 S = 2 := by
  have e := ledger (q:=3) h
  simp only [if_neg (small_out h (by decide : 3≤5)),
    show val 3 10=0 by decide +kernel, show val 3 2=0 by decide +kernel, show val 3 9=2 by decide +kernel,
    show val 3 5=0 by decide +kernel,mul_zero,add_zero,zero_add] at e
  exact e

theorem ledger_five {a : ℕ} {S : Finset ℕ} (h : Kernel a 2 S) : spend 5 S ≤ 1 := by
  have e := ledger (q:=5) h
  simp only [if_neg (small_out h (by decide : 5≤5)),show val 5 10=1 by decide +kernel,
    show val 5 2=0 by decide +kernel, show val 5 9=0 by decide +kernel,show val 5 5=1 by decide +kernel,
    mul_zero,mul_one,add_zero,zero_add] at e
  omega

theorem dvd_two_succ_five (f : ℕ) : 2 ∣ 5^f+1 := by
  have this : Odd (5^f) := (show Odd (5:ℕ) by decide).pow
  obtain ⟨k,hk⟩ := this
  exact ⟨k+1,by omega⟩

theorem ledger_two {a f : ℕ} {S : Finset ℕ} (h : Kernel a f S) : spend 2 S + 1 ≤ a := by
  have e := ledger (q:=2) h
  simp only [if_neg (small_out h (by decide : 2≤5)),show val 2 10=1 by decide +kernel,
    show val 2 2=1 by decide +kernel, show val 2 9=0 by decide +kernel,show val 2 5=0 by decide +kernel,
    mul_zero,mul_one,add_zero] at e
  have v := Nat.prime_two.factorization_pos_of_dvd (by positivity : 5^f+1≠0) (dvd_two_succ_five f)
  change 0 < val 2 (5^f+1) at v
  omega

theorem odd_three_donor (b k : ℕ) (hb : b%3=2) (hk : Odd k) : 0 < val 3 (b^k+1) := by
  obtain ⟨j,rfl⟩ := hk
  apply Nat.prime_three.factorization_pos_of_dvd (by omega)
  apply Nat.dvd_of_mod_eq_zero
  rw [pow_add, pow_mul, Nat.add_mod,Nat.mul_mod,Nat.pow_mod (b^2) j 3,Nat.pow_mod b 2 3,hb]
  norm_num [hb]

theorem ledger_ordinary {a f q : ℕ} {S : Finset ℕ} (h : Kernel a f S) (hq : 5<q) :
    val q (2^a+1) + val q 10 + val q (5^f+1) + spend q S = (if q∈S then 1 else 0) := by
  have no (m : ℕ) (hm : 0<m) (low : m<q) : val q m=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun hd => Nat.not_lt_of_ge (Nat.le_of_dvd hm hd) low)
  have vm9 : val q 9=0 := by
    change (3^2).factorization q = 0
    rw [Nat.factorization_pow,Nat.prime_three.factorization]
    have ne : (3:ℕ)≠q := by omega
    simp [Finsupp.smul_single,ne]
  simpa [no 2 (by decide) (by omega),no 5 (by decide) (by omega),vm9] using ledger (q:=q) h

theorem spend_mono {q : ℕ} {S T : Finset ℕ} (h : T ⊆ S) : spend q T ≤ spend q S :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)
theorem spend_member {q p : ℕ} {S : Finset ℕ} (m : p∈S) : val q (p+1) ≤ spend q S :=
  single_le_sum (f:=fun p => val q (p+1)) (fun _ _ => Nat.zero_le _) m

end CoreTwoFive
