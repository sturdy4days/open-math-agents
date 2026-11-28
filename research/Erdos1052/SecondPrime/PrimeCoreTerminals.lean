import PrimeCoreForest
import GridPrimeTail
import GridFiveTotal
import GridFiveMixed

namespace PrimeCore
open Finset SevenForce CoreTwoFive
open SquareCore (primeWallet)

def good (q : ℕ) (S : Finset ℕ) := (terminals q S).filter (fun p=>p%3=1)
def bad (q : ℕ) (S : Finset ℕ) := terminals q S \ good q S
def code (q p : ℕ) : ℕ×ℕ := (val 2 (p+1)-1,val q (p+1))

theorem good_sub (q : ℕ) (S : Finset ℕ) : good q S ⊆ S := (filter_subset ..).trans sdiff_subset
theorem bad_sub (q : ℕ) (S : Finset ℕ) : bad q S ⊆ S := sdiff_subset.trans sdiff_subset

theorem good_decode {a q f p : ℕ} {S : Finset ℕ} (h : Kernel a q f S) (m : p∈good q S) :
    SquareCore.gridValue q (code q p) = p+1 := by
  obtain ⟨term,res⟩ := mem_filter.mp m
  obtain ⟨ord,nt⟩ := mem_sdiff.mp term
  obtain ⟨pr,big,_⟩ := h.ordinary p ord
  have only {l} (ml : l∈(p+1).primeFactors) : l=2 ∨ l=q := by
    by_cases eq : l=q
    · exact Or.inr eq
    left
    have pl := Nat.prime_of_mem_primeFactors ml
    have hi : l≤5 := by
      by_contra! gt
      exact nt (mem_filter.mpr ⟨ord, gt.trans_le (le_child ml eq)⟩)
    have l3 : l≠3 := by
      rintro rfl
      have dv := Nat.dvd_of_mem_primeFactors ml
      omega
    have l5 : l≠5 := by
      rintro rfl
      have v : 0<val 5 (p+1) := pl.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors ml)
      have v' := spend_member (q:=5) ord
      have e := ledger_five h
      omega
    interval_cases l <;> first | rfl | contradiction
  have pos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) (odd_two_succ pr big)
  have eq : (p+1).factorization 2-1+1=(p+1).factorization 2 := by omega
  simp only [SquareCore.gridValue,code,CoreTwoFive.val,eq]
  have qpos := h.prime.pos
  have qbig := h.big
  apply Nat.eq_of_factorization_eq (by positivity) (by omega)
  intro l
  rw [Nat.factorization_mul (by positivity) (by positivity),Nat.factorization_pow,Nat.factorization_pow,
    Nat.prime_two.factorization,h.prime.factorization]
  have q2 : q≠2 := by omega
  by_cases e2 : l=2
  · subst l; simp [Finsupp.smul_single,q2]
  by_cases eq : l=q
  · subst l; simp [Finsupp.smul_single,q2.symm]
  have absent : (p+1).factorization l=0 := by
    by_contra nz
    have ml : l∈(p+1).primeFactors := by
      rw [←Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr nz
    exact (only ml).elim e2 eq
  simp [Finsupp.smul_single,e2,eq,absent]

theorem code_product {a q f : ℕ} {S : Finset ℕ} (h : Kernel a q f S) :
    (∏p∈good q S,cost p)=∏x∈(good q S).image (code q),primeWallet q x := by
  have inj : Set.InjOn (code q) (good q S : Set ℕ) := by
    intro x hx y hy eq
    have e := congrArg (SquareCore.gridValue q) eq
    rw [good_decode h hx,good_decode h hy] at e
    omega
  rw [prod_image inj]
  apply prod_congr rfl
  intro p m
  obtain ⟨pr,big,ne⟩ := h.ordinary p (good_sub _ _ m)
  have res := (mem_filter.mp m).2
  simp [primeWallet,good_decode h m,cost,big,ne,res,pr]

theorem pure_comparison (q : ℕ) (x : ℕ×ℕ) (pure : x.2=0) : primeWallet q x ≤ goodWallet x := by
  have same : SquareCore.gridValue q x=gridFiveValue x := by
    simp [SquareCore.gridValue,gridFiveValue,pure]
  unfold primeWallet goodWallet
  dsimp only
  rw [same]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 ⟨h1.1,h1.2.2⟩)
  · exact cost_one h2.1
  · rfl

theorem grid_large_prime {q : ℕ} (hq : 401≤q) (s : Finset (ℕ×ℕ)) :
    (∏x∈s,primeWallet q x) < (1325/1000:ℚ)*(400/398) := by
  let T := s.filter (fun x=>x.2=0)
  have sub : T⊆s := filter_subset ..
  have pure := pure_grid T (fun _ m => (mem_filter.mp m).2)
  have small : (∏x∈T,primeWallet q x) < 1325/1000 :=
    (prod_le_prod (fun x _ => zero_le_one.trans (SquareCore.primeWallet_one q x))
      (fun x m => pure_comparison q x (mem_filter.mp m).2)).trans_lt pure
  have mixed := SquareCore.mixed_grid_401 hq (s\T) (by
    intro x hx
    have notPure : x.2≠0 := fun eq => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,eq⟩)
    omega)
  rw [←prod_sdiff sub,mul_comm]
  exact (mul_le_mul_of_nonneg_left mixed (prod_nonneg (fun x _ => zero_le_one.trans (SquareCore.primeWallet_one q x)))).trans_lt
    (mul_lt_mul_of_pos_right small (by norm_num))

theorem bad_residue {a q f p : ℕ} {S : Finset ℕ} (h : Kernel a q f S) (m : p∈bad q S) : p%3=2 := by
  obtain ⟨pr,big,_⟩ := h.ordinary p (bad_sub _ _ m)
  have not_one : p%3≠1 := fun eq => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,eq⟩)
  have nd : ¬3∣p := fun dv => (show (3:ℕ)≠p by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp dv)
  omega

theorem count_bad {a q f : ℕ} {S : Finset ℕ} (h : Kernel a q f S) : (bad q S).card ≤ spend 3 S := by
  calc
    _ = ∑ _p∈bad q S, 1 := by simp
    _ ≤ spend 3 (bad q S) := by
      apply sum_le_sum
      intro p mp
      have res := bad_residue h mp
      exact Nat.prime_three.factorization_pos_of_dvd (by omega) (by omega)
    _ ≤ _ := spend_mono (bad_sub ..)

theorem bad_bound {a q f : ℕ} {S : Finset ℕ} (h : Kernel a q f S) : (∏p∈bad q S,cost p) ≤ 1122/1000 := by
  have count := count_bad h
  have e := ledger_three h
  have lim : (bad q S).card≤1 := by omega
  by_cases em : bad q S=∅
  · simp [em]; norm_num
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp (by have := card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr em); omega : (bad q S).card=1)
  have mp : p∈bad q S := hp ▸ mem_singleton_self p
  rw [hp,prod_singleton]
  exact bad_wallet_le (h.ordinary _ (bad_sub _ _ mp)).2.1 (h.ordinary _ (bad_sub _ _ mp)).1 (bad_residue h mp)

theorem odd_no_bad {a q f : ℕ} {S : Finset ℕ} (h : Kernel a q f S) (odd : Odd a) : bad q S=∅ := by
  have e := ledger_three h
  have sp := odd_three_donor 2 a (by decide) odd
  have lim := count_bad h
  apply card_eq_zero.mp
  omega

end PrimeCore
