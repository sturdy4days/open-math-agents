import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An elementary bound on prime-power components of unitary perfect numbers
with bounded rank, expressed for any exact product of denominator ratios. -/
namespace SevenForce
open Finset

private theorem inverse_gap (S : Finset ℕ) (d : ℕ→ℕ) :
    1-(∑ i∈S, (1:ℚ)/(d i+1)) ≤ ∏ i∈S, ((d i:ℚ)/(d i+1)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [prod_insert hi,sum_insert hi]
    let u : ℚ := 1/(d i+1)
    let total : ℚ := ∑ j∈S,1/(d j+1)
    have hu : 0≤u := by dsimp [u]; positivity
    have ht : 0≤total := sum_nonneg fun j _ => by positivity
    have hr : 0≤((d i:ℚ)/(d i+1)) := by positivity
    have he : (d i:ℚ)/(d i+1) = 1-u := by dsimp [u]; field_simp; ring
    have hm := mul_le_mul_of_nonneg_left ih hr
    rw [he] at hm ⊢
    change (1-u)*(1-total) ≤ _ at hm
    change 1-(u+total)≤_
    nlinarith [mul_nonneg hu ht]

/-- Any proper prefix has a remaining component at most twice the rank times
the prefix denominator. The theorem uses the universal rank cutoff nine. -/
private theorem next_denominator {S T : Finset ℕ} {d : ℕ→ℕ} (hd : ∀ i∈S,0<d i)
    (hcard : S.card≤9) (bal : (∏ i∈S,(d i+1)) = 2 * ∏ i∈S,d i)
    (ts : T⊆S) (strict : T.card<S.card) : ∃ i∈S\T, d i ≤ 18*(∏ j∈T,d j) := by
  let R := S\T
  let A := ∏ i∈T,(d i+1)
  let B := ∏ i∈T,d i
  let C := ∏ i∈R,(d i+1)
  let D := ∏ i∈R,d i
  have hB : 0<B := prod_pos fun i hi => hd i (ts hi)
  have hC : 0<C := prod_pos fun i _ => Nat.succ_pos _
  have hrn : R.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    have t := Finset.card_sdiff_add_card_eq_card ts
    change R.card+T.card=S.card at t
    rw [he,Finset.card_empty] at t
    omega
  have ht : R⊆S := sdiff_subset
  have hDC : D<C := prod_lt_prod_of_nonempty (fun i hi => hd i (ht hi)) (fun i _ => Nat.lt_succ_self _) hrn
  have hn : C*A=2*(D*B) := by
    dsimp [C,A,D,B,R]
    rw [Finset.prod_sdiff ts,Finset.prod_sdiff ts,bal]
  have hA : A<2*B := by
    by_contra! hx
    have ha := Nat.mul_le_mul_left C hx
    have hb := Nat.mul_lt_mul_of_pos_right hDC hB
    nlinarith
  by_contra! hall
  have hpB : (0:ℚ)<B := by exact_mod_cast hB
  have hcC : (0:ℚ)<C := by exact_mod_cast hC
  have hratio : (∏ i∈R,((d i:ℚ)/(d i+1))) = (D:ℚ)/C := by
    simp [D,C,Finset.prod_div_distrib,Nat.cast_prod]
  have hgap := inverse_gap R d
  rw [hratio] at hgap
  have hsum : (∑ i∈R,(1:ℚ)/(d i+1)) < R.card*(1/(18*B:ℚ)) := by
    calc
      _ < ∑ _i∈R,(1/(18*B:ℚ)) := Finset.sum_lt_sum_of_nonempty hrn fun i hi => by
        have hb : 18*B<d i := hall i hi
        have hbq : (18:ℚ)*B < d i := by exact_mod_cast hb
        exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
      _ = _ := by simp
  have hr9 : (R.card:ℚ)≤9 := by exact_mod_cast ((Finset.card_le_card ht).trans hcard)
  have hscaled : R.card*(1/(18*B:ℚ)) ≤ 1/(2*B:ℚ) := by
    calc _ ≤ 9*(1/(18*B:ℚ)) := mul_le_mul_of_nonneg_right hr9 (by positivity)
         _ = _ := by field_simp; ring
  have hD : 1-(1/(2*B:ℚ)) < (D:ℚ)/C := by linarith
  have heq : (A:ℚ)/(2*B)=(D:ℚ)/C := by
    apply (div_eq_div_iff (by positivity : (2*B:ℚ)≠0) (by positivity : (C:ℚ)≠0)).mpr
    exact_mod_cast (by nlinarith [hn] : A*C=D*(2*B))
  rw [← heq] at hD
  have hv : (A:ℚ)+1≤2*B := by exact_mod_cast (show A+1≤2*B by omega)
  have hd := (lt_div_iff₀ (by positivity : (0:ℚ)<2*B)).mp hD
  field_simp at hd
  linarith

/-- For nine or fewer components, every denominator in a product of the
form ∏(d+1)/d=2 is bounded by 18^256. -/
theorem component_bound_nine {S : Finset ℕ} {d : ℕ→ℕ} (hd : ∀ i∈S,0<d i)
    (hcard : S.card≤9) (bal : (∏ i∈S,(d i+1)) = 2 * ∏ i∈S,d i) {i : ℕ} (hi : i∈S) : d i ≤ 18^256 := by
  have build (k : ℕ) (hk : k≤S.card) : ∃ T⊆S, T.card=k ∧
      18*(∏ j∈T,d j) ≤ 18^(2^k) ∧ ∀ x∈T, d x ≤ 18^(2^(k-1)) := by
    induction k with
    | zero => exact ⟨∅,empty_subset _,rfl,by simp,by simp⟩
    | succ k ih =>
      obtain ⟨T,hT,ht,hprod,hmax⟩ := ih (by omega)
      obtain ⟨z,hz,hzB⟩ := next_denominator hd hcard bal hT (by omega : T.card<S.card)
      obtain ⟨hzS,hzT⟩ := mem_sdiff.mp hz
      refine ⟨insert z T,insert_subset hzS hT,by simp [hzT,ht],?_,?_⟩
      · rw [prod_insert hzT,show 2^(k+1)=2^k+2^k by rw [pow_succ]; omega,pow_add]
        calc 18*(d z * ∏ j∈T,d j) = d z*(18*(∏ j∈T,d j)) := by ac_rfl
             _ ≤ _ := Nat.mul_le_mul (hzB.trans hprod) hprod
      · intro x hx
        rw [Nat.add_sub_cancel]
        rcases mem_insert.mp hx with eq|hm
        · exact eq ▸ hzB.trans hprod
        · exact (hmax x hm).trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
  obtain ⟨T,ts,ht,_,hbound⟩ := build S.card le_rfl
  have eq : T=S := Finset.eq_of_subset_of_card_le ts ht.ge
  rw [eq] at hbound
  exact (hbound i hi).trans (Nat.pow_le_pow_right (by decide) (show 2^(S.card-1)≤2^8 from Nat.pow_le_pow_right (by decide) (by omega)))

end SevenForce
