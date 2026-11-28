import FeeEdges
import AtlasRegistered

namespace UnitChain
open Finset SevenForce CoreTwoFive PrimeCore

structure Stage (s : ℕ) (S : Finset ℕ) : Prop where
  eleven : 11∈S
  miss : target s∉S
  thirteen : 1≤s → 13∈S
  fortyThree : 2≤s → 43∈S
  sixtyOne : 3≤s → 61∈S

private theorem only_donor {S : Finset ℕ} {r p t : ℕ} (pr : r.Prime) (budget : spend r S≤1)
    (mp : p∈S) (mt : t∈S) (dv : r∣p+1) (dt : r∣t+1) : p=t := by
  by_contra ne
  have spend1 := spend_member (q:=r) (mem_erase.mpr ⟨ne,mp⟩ : p∈S.erase t)
  have ht := add_sum_erase S (fun l => val r (l+1)) mt
  change val r (t+1)+spend r (S.erase t)=spend r S at ht
  have vp : 0<val r (p+1) := pr.factorization_pos_of_dvd (by omega) dv
  have vt : 0<val r (t+1) := pr.factorization_pos_of_dvd (by omega) dt
  omega

theorem supported {a f s p : ℕ} {S : Finset ℕ} (h : PrimeCore.Kernel a 17 f S)
    (st : Stage s S) (mp : p∈S) (tp : (target s).Prime) (tb : 5<target s) (tn : target s≠17) :
    Allowed s p := by
  obtain ⟨pr,big,ne⟩ := h.ordinary _ mp
  have nt : p≠target s := fun eq => st.miss (eq ▸ mp)
  have notarget : (p+1)%target s≠0 := fun dm => st.miss (forced_successor h mp tp tb tn (Nat.dvd_of_mod_eq_zero dm))
  have f5 : (p+1)%5≠0 := by
    intro rem
    have v : 0<val 5 (p+1) := (by decide : Nat.Prime 5).factorization_pos_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero rem)
    have e := PrimeCore.ledger_five h
    have sp := spend_member (q:=5) mp
    omega
  have res : p%3=1 ∨ p=11 := by
    obtain e|neq := eq_or_ne (p%3) 1
    · exact Or.inl e
    right
    have nd : ¬3∣p := fun dvd => (show (3:ℕ)≠p by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp dvd)
    have b := PrimeCore.ledger_three h
    exact only_donor Nat.prime_three (by omega) mp st.eleven (by omega) (by decide)
  refine ⟨ne,res,nt,notarget,f5,?_,?_,?_⟩
  all_goals first | apply or_iff_not_imp_left.mpr
  · intro ss
    by_cases dv : (p+1)%7=0
    · left
      have e := PrimeCore.ledger_ordinary h (by decide : 5<7) (by decide)
      split_ifs at e <;> exact only_donor (by decide : Nat.Prime 7) (by omega) mp
        (st.thirteen (by omega)) (Nat.dvd_of_mod_eq_zero dv) (by decide)
    · exact Or.inr dv
  · intro ss
    by_cases dv : (p+1)%11=0
    · left
      have e := PrimeCore.ledger_ordinary h (by decide : 5<11) (by decide)
      split_ifs at e <;> exact only_donor (by decide : Nat.Prime 11) (by omega) mp
        (st.fortyThree (by omega)) (Nat.dvd_of_mod_eq_zero dv) (by decide)
    · exact Or.inr dv
  · intro ss
    by_cases dv : (p+1)%31=0
    · left
      have e := PrimeCore.ledger_ordinary h (by decide : 5<31) (by decide)
      split_ifs at e <;> exact only_donor (by decide : Nat.Prime 31) (by omega) mp
        (st.sixtyOne (by omega)) (Nat.dvd_of_mod_eq_zero dv) (by decide)
    · exact Or.inr dv

def weighted (s p : ℕ) : ℚ := gain p * UnitChain.price s p

theorem weighted_one {p s : ℕ} (big : 5<p) : 1≤weighted s p := by
  apply one_le_mul_of_one_le_of_one_le _ (UnitChain.price_one s big)
  have pp : (0:ℚ)<p := by exact_mod_cast (show 0<p by omega)
  exact (le_div_iff₀ pp).mpr (by linarith)

theorem forest_upper {a f s : ℕ} {S : Finset ℕ} (h : PrimeCore.Kernel a 17 f S) (hs : s<4)
    (allowed : ∀p∈S,Allowed s p) :
    (∏p∈S,gain p) ≤ ∏p∈PrimeCore.terminals 17 S,weighted s p := by
  classical
  have sub : PrimeCore.branching 17 S ⊆ S := filter_subset ..
  have gt {p} (m : p∈PrimeCore.branching 17 S) : 5<PrimeCore.child 17 p := (mem_filter.mp m).2
  have dv {p} (m : p∈PrimeCore.branching 17 S) := Nat.dvd_of_mem_primeFactors (PrimeCore.child_mem (gt m))
  have pr {p} (m : p∈PrimeCore.branching 17 S) := Nat.prime_of_mem_primeFactors (PrimeCore.child_mem (gt m))
  have into : ∀p∈PrimeCore.branching 17 S,PrimeCore.child 17 p ∈ S := fun _ m =>
    forced_successor h (sub m) (pr m) (gt m) (child_ne (gt m)) (dv m)
  have inj : Set.InjOn (PrimeCore.child 17) (PrimeCore.branching 17 S : Set ℕ) := by
    intro p mp r mr eq
    by_contra ne
    let ell := PrimeCore.child 17 p
    have vp : 0<val ell (p+1) := (pr mp).factorization_pos_of_dvd (by omega) (dv mp)
    have vr : 0<val ell (r+1) := (pr mp).factorization_pos_of_dvd (by omega) (eq.symm ▸ dv mr)
    have s : ({p,r} : Finset ℕ) ⊆ S := by
      intro z hz; simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl; exact sub mp; exact sub mr
    have c := spend_mono (q:=ell) s
    simp [spend,ne] at c
    have e := ledger_ordinary h (gt mp) (child_ne (gt mp))
    change _ + spend ell S = _ at e
    rw [if_pos (into p mp)] at e
    change val ell (p+1)+val ell (r+1) ≤ spend ell S at c
    omega
  apply UnitaryForest.cancel_potential sub (PrimeCore.child 17) into inj gain (weighted s)
  · exact fun _ m => (gain_pos (h.ordinary _ m).2.1).le
  · exact fun _ m => zero_lt_one.trans_le (weighted_one (h.ordinary _ m).2.1)
  · intro p m; exact le_mul_of_one_le_right (gain_pos (h.ordinary _ m).2.1).le (UnitChain.price_one s (h.ordinary p m).2.1)
  · intro p m
    have big := (h.ordinary _ (sub m)).2.1
    have qbig := gt m
    have cop := (Nat.coprime_primes Nat.prime_two (pr m)).mpr (by omega)
    have edge := fee_edge hs (h.ordinary _ (sub m)).1 big (pr m) qbig (child_ne qbig) (allowed p (sub m))
      (cop.mul_dvd_of_dvd_of_dvd (odd_two_succ (h.ordinary _ (sub m)).1 big) (dv m))
    exact mul_le_mul_of_nonneg_left edge (gain_pos (h.ordinary _ (into _ m)).2.1).le

end UnitChain
