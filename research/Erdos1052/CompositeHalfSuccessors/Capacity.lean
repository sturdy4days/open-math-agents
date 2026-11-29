import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! # The remaining two-factor budget in the 3967 branch of Erdős 1052 -/

namespace UnitaryCapacity

/-- The unused fourth factor is strictly greater than one. This converts the
published cap on the four repeated primes into a strict hyperbola bound on
any two repeated primes distinct from `3967`. -/
theorem two_factor {S : Finset ℕ} (card : S.card = 4)
    (admissible : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (cap : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (fixed : 3967 ∈ S) {p q : ℕ} (hp : p ∈ S) (hq : q ∈ S)
    (pd : p ≠ 3967) (qd : q ≠ 3967) (distinct : p ≠ q) :
    250014*(p+q) < 5*p*q+1250100 := by
  let R (z : ℕ) : ℚ := (z+1)/((z:ℚ)-6)
  have gt {z : ℕ} (hz : z ∈ S) : 1 < R z := by
    have big : (128:ℚ) ≤ z := by exact_mod_cast (admissible z hz).1
    dsimp [R]; rw [lt_div_iff₀ (by linarith)]; linarith
  let T : Finset ℕ := {3967,p,q}
  have size : T.card = 3 := by simp [T, pd.symm, qd.symm, distinct]
  obtain ⟨w, hw, outside⟩ := Finset.exists_mem_notMem_of_card_lt_card (show T.card < S.card by omega)
  have sub : insert w T ⊆ S := by
    intro x hx
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have mono := Finset.prod_le_prod_of_subset_of_one_le (f:=R) sub
    (fun z h => le_of_lt ((by norm_num : (0:ℚ) < 1).trans (gt (sub h))))
    (fun z h _ => (gt h).le)
  have Rcap : ∏ z ∈ S, R z ≤ 2101/2097 := by
    simpa only [R,card,Nat.cast_ofNat,sub_sub,show (2:ℚ)+4=6 by norm_num] using cap
  have pos : 0 < ∏ z ∈ T, R z := Finset.prod_pos fun z hz =>
    (by norm_num : (0:ℚ) < 1).trans (gt (sub (Finset.mem_insert_of_mem hz)))
  have h := (lt_mul_of_one_lt_left pos (gt hw)).trans_le
    (show R w * (∏ z ∈ T, R z) ≤ 2101/2097 by simpa [outside] using mono.trans Rcap)
  have full : (3968/3961:ℚ)*(((p:ℚ)+1)/((p:ℚ)-6))*(((q:ℚ)+1)/((q:ℚ)-6)) < 2101/2097 := by
    have prod3 : (∏ z ∈ T, R z) = R 3967 * (R p * R q) := by
      simp [T,pd.symm,qd.symm,distinct]
    rw [prod3, show R 3967 = 3968/3961 by norm_num [R]] at h
    simpa only [mul_assoc] using h
  have hp128 : (128:ℚ) ≤ p := by exact_mod_cast (admissible p hp).1
  have hq128 : (128:ℚ) ≤ q := by exact_mod_cast (admissible q hq).1
  have ppos : 0 < (p:ℚ)-6 := by linarith
  have qpos : 0 < (q:ℚ)-6 := by linarith
  field_simp [ppos,qpos] at full
  exact_mod_cast (show (250014:ℚ)*(p+q) < 5*p*q+1250100 by nlinarith only [full])

/-- Both other repeated primes exceed the indicated thresholds when either of
the two Fermat-related divisors is already in the support. -/
theorem pair_thresholds {p q : ℕ} (h : 250014*(p+q) < 5*p*q+1250100) :
    (p = 61441 → 268572 ≤ q) ∧ (p = 65537 → 210940 ≤ q) := by
  constructor <;> rintro rfl <;> omega

/-- Every coordinate is at least 50003, and two coordinates off `3967` cannot
both be at most 100003. The constants come from the same strict hyperbola. -/
theorem four_floors {p q : ℕ} (hp : 128 ≤ p) (hq : 128 ≤ q)
    (h : 250014*(p+q) < 5*p*q+1250100) :
    50003 ≤ p ∧ 50003 ≤ q ∧ 100004 ≤ max p q := by
  have lp : 50003 ≤ p := by
    by_contra! small
    have bp : p*q ≤ 50002*q := Nat.mul_le_mul_right _ (by omega)
    nlinarith only [h,bp,hp]
  have lq : 50003 ≤ q := by
    by_contra! small
    have bq : p*q ≤ p*50002 := Nat.mul_le_mul_left _ (by omega)
    nlinarith only [h,bq,hq]
  refine ⟨lp,lq,?_⟩
  by_contra! small
  have bp : p ≤ 100003 := (le_max_left p q).trans (by omega)
  have bq : q ≤ 100003 := (le_max_right p q).trans (by omega)
  have fac : ((5*(p:ℤ)-250014)*(5*(q:ℤ)-250014)) ≤ 250001*250001 := by
    exact mul_le_mul (by omega) (by omega) (by omega) (by norm_num)
  have hz : 250014*((p:ℤ)+q) < 5*p*q+1250100 := by exact_mod_cast h
  nlinarith only [fac,hz]

/-- The strict two-factor constraint as the exact integer lower threshold
for the second coordinate. -/
theorem second_threshold_iff {p q : ℕ} (hp : 50003 ≤ p) :
    250014*(p+q) < 5*p*q+1250100 ↔
      (250014*p-1250100)/(5*p-250014) + 1 ≤ q := by
  have pos : 0 < 5*p-250014 := by omega
  rw [Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul pos]
  rw [Nat.mul_sub, Nat.mul_comm q (5*p), Nat.mul_comm q 250014]
  have hq : 250014*q ≤ 5*p*q := Nat.mul_le_mul_right q (by omega)
  constructor <;> intro h <;> omega

end UnitaryCapacity
