import PrimeCoreTerminals

/-! For even a and q equal to one modulo three, the binary seed forces
a prime other than eleven that spends the single available factor of three. -/
namespace PrimeCore
open Finset CoreTwoFive

private theorem list_two {s : List ℕ} (h : s.prod%3=2) : ∃ p∈s,p%3=2 := by
  induction s with
  | nil => contradiction
  | cons x s ih =>
    by_cases d : x%3=2
    · exact ⟨x,List.mem_cons_self,d⟩
    have m : s.prod%3=2 := by
      rw [List.prod_cons,Nat.mul_mod] at h
      have ax : x%3=0 ∨ x%3=1 := by omega
      by_contra ne
      have bs : s.prod%3=0 ∨ s.prod%3=1 := by omega
      rcases ax with aa|aa <;> rcases bs with bb|bb <;> simp [aa,bb] at h
    obtain ⟨p,mem,res⟩ := ih m
    exact ⟨p,List.mem_cons_of_mem _ mem,res⟩

private theorem eleven_no_square_succ (x : ℕ) : ¬11∣x*x+1 := by
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod]
  generalize hx : x%11=y
  have lt : y<11 := hx ▸ Nat.mod_lt _ (by decide)
  interval_cases y <;> decide

theorem even_seed_two_prime {a q f : ℕ} {S : Finset ℕ} (h : Kernel a q f S)
    (ev : Even a) : ∃p : ℕ, p.Prime ∧ 5<p ∧ p%3=2 ∧ p≠11 ∧ p∣2^a+1 := by
  obtain ⟨k,hk⟩ := ev
  have aeq : a=2*k := by omega
  have twomod : 2^a+1 ≡ 2 [MOD 3] := by
    rw [aeq,pow_mul]
    have e := (show 2^2 ≡ 1 [MOD 3] by decide).pow k
    simpa using e.add_right 1
  let b := 2^a+1
  have bn : b≠0 := by dsimp [b]; positivity
  have res : b.primeFactorsList.prod%3=2 := by
    rw [Nat.prod_primeFactorsList bn]; exact twomod
  obtain ⟨p,mp,m3⟩ := list_two res
  have pp := Nat.prime_of_mem_primeFactorsList mp
  have dv := Nat.dvd_of_mem_primeFactorsList mp
  have odd : Odd b := by
    have ap := at_least_two h
    have even : Even (2^a) := (by decide : Even 2).pow_of_ne_zero (by omega)
    exact even.add_one
  have not2 : p≠2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr dv)
  have not5 : p≠5 := by
    rintro rfl
    have e := ledger_five h
    have v : 0<val 5 (2^a+1) := pp.factorization_pos_of_dvd bn dv
    omega
  have not11 : p≠11 := by
    rintro rfl
    unfold b at dv
    rw [hk,pow_add] at dv
    exact eleven_no_square_succ _ dv
  have big : 5<p := by omega
  exact ⟨p,pp,big,m3,not11,dv⟩

theorem even_seed_when_eleven {a q f : ℕ} {S : Finset ℕ} (h : Kernel a q f S)
    (ev : Even a) (sir : 11∈S) : q%3=2 ∧ q∣2^a+1 := by
  obtain ⟨p,pp,big,m3,not11,dv⟩ := even_seed_two_prime h ev
  by_cases same : p=q
  · exact same ▸ ⟨m3,dv⟩
  exfalso
  have m := forced_seed h pp big same dv
  have sum := add_sum_erase S (fun t => val 3 (t+1)) sir
  have subs : p∈S.erase 11 := mem_erase.mpr ⟨not11,m⟩
  have account := spend_member (q:=3) subs
  have active : 0<val 3 (p+1) := Nat.prime_three.factorization_pos_of_dvd (by omega) (by omega)
  have elev : val 3 (11+1)=1 := by decide +kernel
  change val 3 (11+1) + spend 3 (S.erase 11) = spend 3 S at sum
  have e := ledger_three h
  omega

theorem seed_excludes_eleven {a q f : ℕ} {S : Finset ℕ} (h : Kernel a q f S)
    (ev : Even a) (one : q%3=1) : 11∉S := by
  intro sir
  have two := (even_seed_when_eleven h ev sir).1
  omega

theorem bad_bound_improved {a q f : ℕ} {S : Finset ℕ} (h : Kernel a q f S)
    (even : Even a) (cond : q%3=1 ∨ q=11) : (∏p∈bad q S,cost p) ≤ 1055/1000 := by
  have c := count_bad h
  have e := ledger_three h
  by_cases em : bad q S=∅
  · simp [em]; norm_num
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp (by
    have := card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr em); omega : (bad q S).card=1)
  have mp : p∈bad q S := hp ▸ mem_singleton_self p
  have ps := bad_sub _ _ mp
  obtain ⟨pr,big,ne⟩ := h.ordinary _ ps
  rw [hp,prod_singleton]
  apply bad_wallet_le_except big pr (bad_residue h mp)
  · rcases cond with one|rfl
    · exact fun eq => seed_excludes_eleven h even one (eq ▸ ps)
    · exact ne
  · rintro rfl
    have v := spend_member (q:=3) ps
    have z : val 3 (17+1)=2 := by decide +kernel
    omega

#print axioms bad_bound_improved
end PrimeCore
