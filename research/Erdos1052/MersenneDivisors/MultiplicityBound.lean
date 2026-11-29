import SiblingOwners

/-! A quadratic bound for the number of distinct Mersenne children of one
donor. The triangular-sum lemma is from the earlier FixedCoreForkArithmetic
terminal-budget packet. -/
namespace MersenneSiblings
open Finset

private theorem distinct_positive_costs (T : Finset ℕ) (pos : ∀ t ∈ T, 0<t) :
    T.card*(T.card+1) ≤ 2*∑ t ∈ T,t := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert n U big ih =>
    have absent : n ∉ U := fun h => (lt_irrefl n) (big n h)
    have old := ih fun t ht => pos t (mem_insert_of_mem ht)
    have sub : U ⊆ Finset.Ico 1 n := fun t ht =>
      Finset.mem_Ico.mpr ⟨pos t (mem_insert_of_mem ht), big t ht⟩
    have size := Finset.card_le_card sub
    rw [Nat.card_Ico] at size
    have hn := pos n (mem_insert_self n U)
    rw [card_insert_of_notMem absent,sum_insert absent]
    nlinarith [show U.card+1 ≤ n by omega]

private theorem all_large {W : Finset ℕ} (large : ∀w∈W,7≤w) (odd : ∀w∈W,Odd w) :
    W.card*(W.card+6) ≤ exponentSum W := by
  let rank := fun w : ℕ => (w-5)/2
  have info (w : ℕ) (hw : w∈W) : w=2*rank w+5 ∧ 0<rank w := by
    have low := large w hw
    have od := Nat.odd_iff.1 (odd w hw)
    dsimp [rank]
    omega
  have inj : Set.InjOn rank (W : Set ℕ) := by
    intro x hx y hy h
    have x' := (info x hx).1
    have y' := (info y hy).1
    omega
  have bound := distinct_positive_costs (W.image rank) (by
    rintro j hj
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
    exact (info w hw).2)
  rw [card_image_of_injOn inj,sum_image inj] at bound
  unfold exponentSum
  rw [sum_congr rfl (fun w hw=>(info w hw).1), sum_add_distrib,←mul_sum]
  simp only [sum_const,smul_eq_mul] 
  nlinarith

theorem fork_gap {W : Finset ℕ} (large : ∀w∈W,3≤w) (odd : ∀w∈W,Odd w) (no5 : 5∉W) :
    W.card*(W.card+4) ≤ exponentSum W+2 := by
  have seven (w : ℕ) (hw : w∈W) (ne : w≠3) : 7≤w := by
    have od := Nat.odd_iff.1 (odd w hw)
    have lo := large w hw
    have nf : w≠5 := fun e=>no5 (e ▸ hw)
    omega
  by_cases three : 3∈W
  · let S := W.erase 3
    have b := all_large (W:=S) (fun w h=>seven w (mem_erase.mp h).2 (mem_erase.mp h).1)
      (fun w h=>odd w (mem_erase.mp h).2)
    have eq : W=insert 3 S := (insert_erase three).symm
    have ne : 3∉S := notMem_erase 3 W
    rw [eq,card_insert_of_notMem ne]
    have es : exponentSum (insert 3 S) = 3+exponentSum S := sum_insert ne
    rw [es]
    nlinarith
  · have b := all_large (W:=W) (fun w h=>seven w h (fun e=>three (e ▸ h))) odd
    nlinarith

theorem actual_owner_multiplicity {W : Finset ℕ} {n r : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (sole : CorePath243.Sole n) (e : n.factorization 3=5) (hr : r∈n.primeFactors)
    (simple : n.factorization r=1) (fork : 2≤W.card) (large : ∀w∈W,3≤w)
    (primes : ∀w∈W,Nat.Prime (2^w-1)) (child : ∀w∈W,2^w-1∣r+1) :
    W.card*(W.card+4) ≤ Nat.log 2 (ordCompl[2] (r+1))+3 := by
  have no5 : 5∉W := by
    intro h5
    have own31 : 31∣r+1 := child 5 h5
    have sub : W ⊆ {5} := by
      intro w hw
      exact mem_singleton.mpr ((reserved_child unit sole e hr simple own31 (primes w hw)
        (le_trans (by decide) (large w hw)) (child w hw)).2)
    have b := card_le_card sub
    simp at b
    omega
  have odd : ∀w∈W,Odd w := by
    intro w hw
    have h := Nat.Prime.of_mersenne (show Nat.Prime (mersenne w) from primes w hw)
    exact h.odd_of_ne_two (by have := large w hw;omega)
  have gap := fork_gap large odd no5
  have budget := owner_exponent_budget (card_pos.mp (by omega : 0<W.card)) (fun w h=>(large w h).trans' (by decide)) primes child
  omega

#print axioms actual_owner_multiplicity
end MersenneSiblings
