import CofactorShape241
import Cut241Level18

/-! Two distinct large sources are forced even though the primitive cofactor is unfactored. -/
namespace Primitive241
open Exponent257
set_option exponentiation.threshold 2048

theorem profile18 {n : ℕ} (H : ChaseCase n) (ht : 241 ∣ padicValNat 2 n / 8) (h5 : 5 ∣ n) :
    Squarefree cofactor ∧
    2 ≤ cofactor.primeFactorsList.length ∧ cofactor.primeFactorsList.length ≤ 59 ∧
    (∀ q : ℕ, q.Prime → q ∣ cofactor → 6064963585 < q ∧ q ∣ n ∧ orderOf (2 : ZMod q) = 3856) ∧
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ cofactor ∧ q ∣ cofactor) := by
  have bounds (q : ℕ) (hq : q.Prime) (hd : q ∣ cofactor) :
      6064963585 < q ∧ q ∣ n ∧ orderOf (2 : ZMod q) = 3856 := by
    obtain ⟨ho,hm⟩ := all_primitive H ht h5 hq hd
    exact ⟨primitive_lower_18 hq hm (hd.trans cofactor_dvd_source),
      hd.trans (cofactor_dvd_number H ht),ho⟩
  have hsq := cofactor_squarefree H ht
  refine ⟨hsq,two_le_cofactor_length,count_at_most (b := 6064963586) (by decide) (by decide)
      (fun q hq hd => (bounds q hq hd).1),bounds,?_⟩
  have hlen := two_le_cofactor_length
  have nd := hsq.nodup_primeFactorsList
  cases h : cofactor.primeFactorsList with
  | nil => simp [h] at hlen
  | cons p rest =>
    cases rest with
    | nil => simp [h] at hlen
    | cons q tail =>
      have hp : p ∈ cofactor.primeFactorsList := by simp [h]
      have hq : q ∈ cofactor.primeFactorsList := by simp [h]
      have hn : p ∉ q::tail := (List.nodup_cons.mp (h ▸ nd)).1
      exact ⟨p,q,Nat.prime_of_mem_primeFactorsList hp,Nat.prime_of_mem_primeFactorsList hq,
        fun eq => hn (by simp [eq]),Nat.dvd_of_mem_primeFactorsList hp,Nat.dvd_of_mem_primeFactorsList hq⟩

#print axioms profile18
end Primitive241
