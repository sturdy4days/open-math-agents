import PairCoordinates
import FiveRepeated

/-! Every unitary-perfect number coprime to three has at least three
distinct repeated odd primes. -/
namespace ThreeRank
open Finset

theorem no_repeated_pair {n r s : ℕ} (unit : Erdos1052.IsUnitaryPerfect n) (three : ¬3∣n)
    (rp : r.Prime) (sp : s.Prime) (lo : 5 < r) (ord : r < s)
    (supp : ∀ p, p∈({r,s}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) : False := by
  obtain ⟨L,lh,lb⟩ := terminal_ratio unit three supp
  have rs : r≠s := by omega
  rw [prod_insert (by simpa using rs : r∉({s}:Finset ℕ)),prod_singleton] at lb
  have cg {a b : ℕ} (ab : 2 ≤ a) (bb : 2 ≤ b) (hr : a ≤ r) (hs : b ≤ s) :
      (1025/1024:ℚ)*(component r 2*component s 2) ≤ (1025/1024)*(component a 2*component b 2) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul (component_base ab hr) (component_base bb hs) <;> unfold component <;> positivity
  have cp : 0≤(1025/1024:ℚ)*(component r 2*component s 2) := by unfold component; positivity
  by_cases small : r=7
  · subst r
    have hi : 11 ≤ s := by by_contra! low; interval_cases s <;> contradiction
    have bm := budget_mono (by decide) (by decide) (le_refl 7) hi
    have ct := pair_leaf_bound lo ord L lh (t:=287/720) ((sub_le_sub_right bm _).trans (by norm_num [budget])) (by norm_num)
    rw [if_pos rfl] at ct
    have core := cg (by decide) (by decide) (le_refl 7) hi
    have lim := mul_le_mul ct core cp (by norm_num)
    exact (not_lt_of_ge (lb.trans lim)) (by norm_num [component])
  · have rb : 11 ≤ r := by by_contra! low; interval_cases r <;> contradiction
    have sb : 13 ≤ s := by
      by_contra! low
      obtain rfl : s=12 := by omega
      norm_num at sp
    have bm := budget_mono (by decide) (by decide) rb sb
    have ct := pair_leaf_bound lo ord L lh (t:=199/720) ((sub_le_sub_right bm _).trans (by norm_num [budget])) (by norm_num)
    rw [if_neg small] at ct
    have core := cg (by decide) (by decide) rb sb
    have lim := mul_le_mul ct core cp (by norm_num)
    exact (not_lt_of_ge (lb.trans lim)) (by norm_num [component])

theorem three_repeated_odd {n : ℕ} {R : Finset ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (three : ¬3∣n) (supp : ∀p, p∈R ↔ p.Prime ∧ p≠2 ∧ p^2∣n) : 3 ≤ R.card := by
  obtain ⟨p,q,ne,pp,p2,psq,pout,qp,q2,qsq,qout⟩ := ThreeFree17.two_repeated_outside unit three
  have big (w : ℕ) (wp : w.Prime) (w2 : w≠2) (sq : w^2∣n) (out : w∉({5,17,29}:Finset ℕ)) :
      5 < w := by
    have lt := wp.two_le
    have w3 : w≠3 := by rintro rfl; exact three ((dvd_pow_self 3 (by decide : (2:ℕ)≠0)).trans sq)
    have w5 : w≠5 := by rintro rfl; exact out (by decide)
    by_contra! sm
    interval_cases w <;> contradiction
  have pm := (supp p).mpr ⟨pp,p2,psq⟩
  have qm := (supp q).mpr ⟨qp,q2,qsq⟩
  by_contra! low
  have sub : ({p,q}:Finset ℕ)⊆R := insert_subset pm (singleton_subset_iff.mpr qm)
  have eq : ({p,q}:Finset ℕ)=R := eq_of_subset_of_card_le sub (by simpa [ne] using (show R.card ≤ 2 by omega))
  rcases lt_or_gt_of_ne ne with pq|qp'
  · apply no_repeated_pair unit three pp qp (big p pp p2 psq pout) pq
    simpa only [eq] using supp
  · apply no_repeated_pair unit three qp pp (big q qp q2 qsq qout) qp'
    rwa [Finset.pair_comm,eq]

#print axioms no_repeated_pair
#print axioms three_repeated_odd
end ThreeRank
