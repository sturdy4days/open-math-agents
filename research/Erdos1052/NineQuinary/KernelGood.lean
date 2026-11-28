import KernelForest
import GridFiveTotal
import GridFiveMixed

namespace CoreTwoFive
open SevenForce Finset

def good (S : Finset ℕ) := (terminals S).filter (fun p => p%3=1)
def bad (S : Finset ℕ) := terminals S \ good S
def code (p : ℕ) : ℕ×ℕ := (val 2 (p+1)-1, val 5 (p+1))

theorem good_sub (S : Finset ℕ) : good S ⊆ S := (filter_subset ..).trans sdiff_subset
theorem bad_sub (S : Finset ℕ) : bad S ⊆ S := sdiff_subset.trans sdiff_subset
theorem bad_residue {a f p : ℕ} {S : Finset ℕ} (h : Kernel a f S) (m : p∈bad S) :
    p%3=2 := by
  have ord := h.ordinary _ (bad_sub _ m)
  have not_one : p%3≠1 := fun eq => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,eq⟩)
  have p3 : ¬3∣p := fun dv => (show (3:ℕ)≠p by omega)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three ord.1).mp dv)
  omega

theorem good_decode {a f p : ℕ} {S : Finset ℕ} (h : Kernel a f S) (m : p∈good S) :
    gridFiveValue (code p)=p+1 := by
  obtain ⟨term,res⟩ := mem_filter.mp m
  obtain ⟨ord,nt⟩ := mem_sdiff.mp term
  obtain ⟨prime,big⟩ := h.ordinary _ ord
  have only {q} (mq : q∈(p+1).primeFactors) : q=2 ∨ q=5 := by
    have pr := Nat.prime_of_mem_primeFactors mq
    have hi : q≤5 := by
      by_contra! gt
      exact nt (mem_filter.mpr ⟨ord,gt.trans_le (le_successor mq)⟩)
    have nd : q≠3 := by
      rintro rfl
      have dvd := Nat.dvd_of_mem_primeFactors mq
      omega
    interval_cases q <;> first | omega | norm_num at pr
  have pos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) (odd_two_succ prime big)
  have eq : (p+1).factorization 2-1+1 = (p+1).factorization 2 := by omega
  simp only [gridFiveValue,code,val,eq]
  apply Nat.eq_of_factorization_eq (by positivity) (by omega)
  intro q
  rw [Nat.factorization_mul (by positivity) (by positivity),Nat.factorization_pow,
    Nat.factorization_pow,Nat.prime_two.factorization,(by decide : Nat.Prime 5).factorization]
  by_cases e2 : q=2
  · subst q; simp
  by_cases e5 : q=5
  · subst q; simp
  have absent : (p+1).factorization q=0 := by
    by_contra nz
    have memq : q∈(p+1).primeFactors := by
      rw [←Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr nz
    exact (only memq).elim e2 e5
  simp [Finsupp.smul_single,e2,e5,absent]

theorem code_inj {a f : ℕ} {S G : Finset ℕ} (h : Kernel a f S) (sub : G⊆good S) :
    Set.InjOn code (G : Set ℕ) := by
  intro x hx y hy eq
  have e := congrArg gridFiveValue eq
  rw [good_decode h (sub hx), good_decode h (sub hy)] at e
  omega

theorem code_product {a f : ℕ} {S G : Finset ℕ} (h : Kernel a f S) (sub : G⊆good S) :
    (∏p∈G,cost p)=∏x∈G.image code,goodWallet x := by
  rw [prod_image (code_inj h sub)]
  apply prod_congr rfl
  intro p m
  obtain ⟨pr,big⟩ := h.ordinary p (good_sub _ (sub m))
  have res := (mem_filter.mp (sub m)).2
  simp [goodWallet,good_decode h (sub m),cost,big,pr,res]

theorem good_bound {a f : ℕ} {S : Finset ℕ} (h : Kernel a f S) :
    (∏p∈good S,cost p) < 1515/1000 := by
  rw [code_product h (by rfl : good S ⊆ good S)]
  exact full_grid _

theorem good_bound_two {a : ℕ} {S : Finset ℕ} (h : Kernel a 2 S) :
    (∏p∈good S,cost p) < (1325/1000)*(1099/1000) := by
  let G := good S
  let H := G.filter (fun p => 0 < val 5 (p+1))
  have sub : H⊆G := filter_subset ..
  have pm : H.card ≤ 1 := by
    calc
      H.card = ∑ _p∈H, 1 := by simp
      _ ≤ spend 5 H := sum_le_sum (fun p m => (mem_filter.mp m).2)
      _ ≤ spend 5 S := spend_mono (sub.trans (good_sub S))
      _ ≤ 1 := ledger_five h
  have pair : (∏p∈H,cost p) ≤ 1099/1000 := by
    by_cases em : H=∅
    · simp [em]; norm_num
    obtain ⟨p,hp⟩ := Finset.card_eq_one.mp (by have := card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr em); omega : H.card=1)
    have mp : p∈H := hp ▸ mem_singleton_self p
    rw [hp,prod_singleton]
    have mx : 0<(code p).2 := (mem_filter.mp mp).2
    have sx : ({p} : Finset ℕ) ⊆ good S := singleton_subset_iff.mpr (sub mp)
    have eq := code_product h sx
    simp only [prod_singleton,image_singleton] at eq
    rw [eq]; exact mixed_wallet_le _ mx
  have pure : (∏p∈G\H,cost p) < 1325/1000 := by
    rw [code_product h (show G\H ⊆ good S from sdiff_subset)]
    apply pure_grid
    intro x hx
    obtain ⟨p,mp,rfl⟩ := mem_image.mp hx
    obtain ⟨mg,mh⟩ := mem_sdiff.mp mp
    have np : ¬0<val 5 (p+1) := fun pos => mh (mem_filter.mpr ⟨mg,pos⟩)
    exact Nat.eq_zero_of_not_pos np
  change (∏p∈G,cost p) < _
  rw [←prod_sdiff sub]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left pair
    (prod_nonneg (fun p m => zero_le_one.trans (cost_one (h.ordinary _ (good_sub _ (mem_sdiff.mp m).1)).2))))
    (mul_lt_mul_of_pos_right pure (by norm_num))
end CoreTwoFive
