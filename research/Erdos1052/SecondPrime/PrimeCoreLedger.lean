import KernelLedger
import GridBasics
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

namespace PrimeCore
open Finset CoreTwoFive

/-- After the factor 10 from 3² has forced a simple 5, the equation cancels
to twice the two varying seeds against three times their prime powers. -/
structure Kernel (a q f : ℕ) (S : Finset ℕ) : Prop where
  prime : q.Prime
  big : 5<q
  ordinary : ∀ p∈S,p.Prime ∧ 5<p ∧ p≠q
  balance : 2*(2^a+1)*(q^f+1)*(∏p∈S,(p+1)) = 3*2^a*q^f*(∏p∈S,p)

theorem ledger {a q f l : ℕ} {S : Finset ℕ} (h : Kernel a q f S) :
    val l 2 + val l (2^a+1) + val l (q^f+1) + spend l S =
    val l 3 + a*val l 2 + f*val l q + (if l∈S then 1 else 0) := by
  classical
  have nonzero (p) (m : p∈S) : p≠0 := (h.ordinary p m).1.ne_zero
  have ps : (∏ p∈S,p) ≠ 0 := Finset.prod_ne_zero_iff.mpr nonzero
  have ps' : (∏ p∈S,(p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  have count : val l (∏ p∈S,p) = if l∈S then 1 else 0 := by
    unfold CoreTwoFive.val
    rw [Nat.factorization_prod nonzero,Finsupp.finsetSum_apply]
    calc
      _ = ∑ p∈S, if p=l then 1 else 0 := by
        apply sum_congr rfl; intro p hp; rw [(h.ordinary p hp).1.factorization]
        by_cases e : p=l <;> simp [e]
      _ = _ := by simp
  have eq := congrArg (fun n : ℕ => n.factorization l) h.balance
  have pq := h.prime.pos
  rw [Nat.factorization_mul (by positivity) ps',Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by decide) (by positivity),Nat.factorization_mul (by positivity) ps,
    Nat.factorization_mul (by positivity) (by positivity),Nat.factorization_mul (by decide) (by positivity),
    Nat.factorization_prod (fun p _ => by omega),Nat.factorization_pow,Nat.factorization_pow] at eq
  simpa only [CoreTwoFive.val,spend,Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,count] using eq

theorem qval {a q f l : ℕ} {S : Finset ℕ} (h : Kernel a q f S) (ne : l≠q) : val l q=0 := by
  unfold CoreTwoFive.val; rw [h.prime.factorization]; simp [ne.symm]

theorem small_out {a q f l : ℕ} {S : Finset ℕ} (h : Kernel a q f S) (low : l≤5) : l∉S :=
  fun m => (not_lt_of_ge low) (h.ordinary l m).2.1

theorem ledger_three {a q f : ℕ} {S : Finset ℕ} (h : Kernel a q f S) :
    val 3 (2^a+1) + val 3 (q^f+1) + spend 3 S = 1 := by
  have big := h.big
  simpa [show val 3 2=0 by decide +kernel,show val 3 3=1 by decide +kernel,
    qval h (by omega : 3≠q),small_out h (by decide : 3≤5)] using ledger (l:=3) h

theorem ledger_five {a q f : ℕ} {S : Finset ℕ} (h : Kernel a q f S) :
    val 5 (2^a+1) + val 5 (q^f+1) + spend 5 S = 0 := by
  have big := h.big
  simpa [show val 5 2=0 by decide +kernel,show val 5 3=0 by decide +kernel,
    qval h (by omega : 5≠q),small_out h (by decide : 5≤5)] using ledger (l:=5) h

theorem at_least_two {a q f : ℕ} {S : Finset ℕ} (h : Kernel a q f S) : 2≤a := by
  have big := h.big
  have eq := ledger (l:=2) h
  simp [show val 2 2=1 by decide +kernel,show val 2 3=0 by decide +kernel,
    qval h (by omega : 2≠q),small_out h (by decide : 2≤5)] at eq
  have odd : Odd (q^f) := (h.prime.odd_of_ne_two (by omega)).pow
  obtain ⟨k,hk⟩ := odd
  have dv : 2∣q^f+1 := ⟨k+1,by omega⟩
  have v : 0<val 2 (q^f+1) := Nat.prime_two.factorization_pos_of_dvd (by positivity) dv
  omega

theorem ledger_ordinary {a q f l : ℕ} {S : Finset ℕ} (h : Kernel a q f S) (big : 5<l) (ne : l≠q) :
    val l (2^a+1) + val l (q^f+1) + spend l S = (if l∈S then 1 else 0) := by
  have no (m : ℕ) (hm : 0<m) (low : m<l) : val l m=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun hd => Nat.not_lt_of_ge (Nat.le_of_dvd hm hd) low)
  simpa [no 2 (by decide) (by omega),no 3 (by decide) (by omega),qval h ne] using ledger (l:=l) h

theorem excluded_two_six {a q f : ℕ} {S : Finset ℕ} (h : Kernel a q f S) : a≠2 ∧ a≠6 := by
  have e := ledger_five h
  constructor <;> rintro rfl
  · have v : val 5 (2^2+1)=1 := by decide +kernel
    omega
  · have v : val 5 (2^6+1)=1 := by decide +kernel
    omega

theorem forced_seed {a q f l : ℕ} {S : Finset ℕ} (h : Kernel a q f S) (pr : l.Prime)
    (big : 5<l) (ne : l≠q) (dv : l∣2^a+1) : l∈S := by
  by_contra miss
  have e := ledger_ordinary h big ne
  rw [if_neg miss] at e
  have v : 0<val l (2^a+1) := pr.factorization_pos_of_dvd (by positivity) dv
  omega

theorem excluded_four {q f : ℕ} {S : Finset ℕ} (h : Kernel 4 q f S) (ne : 17≠q) : False := by
  have m := forced_seed h (by decide : Nat.Prime 17) (by decide) ne (by decide)
  have e := ledger_three h
  have v := spend_member (q:=3) m
  have big : val 3 (17+1)=2 := by decide +kernel
  omega

end PrimeCore
