import Envelope
import Donors
import ThreeFree

/-! A second weight prices simple odd components contributing a factor of 5, 7, 13, or 19. -/
namespace UnitaryCost

structure Scenario where
  five : Bool
  seven : Bool
  thirteen : Bool
  nineteen : Bool

def pivots : Finset ℕ := {5,7,13,19}

def Scenario.low (s : Scenario) : Finset ℕ := pivots.filter (fun p =>
  (if p=5 then s.five else if p=7 then s.seven else if p=13 then s.thirteen else s.nineteen) = true)

def actual (n : ℕ) : Scenario :=
  ⟨decide (n.factorization 5 ≤ 2),decide (n.factorization 7 ≤ 1),
   decide (n.factorization 13 ≤ 1),decide (n.factorization 19 ≤ 1)⟩

def cap (p : ℕ) : ℕ := if p=5 then 2 else 1

theorem mem_low (p n : ℕ) : p ∈ (actual n).low ↔ p ∈ pivots ∧ n.factorization p ≤ cap p := by
  rw [Scenario.low, Finset.mem_filter]
  refine and_congr_right fun hp => ?_
  simp only [pivots, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp [actual,cap]

def slots (s : Scenario) (p : ℕ) : ℕ := (s.low.filter (fun ℓ => ℓ∣p+1)).card

def tickets (s : Scenario) (p e : ℕ) : ℕ := if e=1 then slots s p else 0

def limit (s : Scenario) : ℕ := ∑ ℓ ∈ s.low, cap ℓ

def base2 : ℚ := 20001/20000

def charge : ℚ := 91/90

def allowance (s : Scenario) (p : ℕ) : ℕ :=
  if p=5 ∧ p∉s.low then 4 else 2

def allowedSimple (s : Scenario) (p : ℕ) : Prop := p%3=1 ∧ (p∈pivots → p∈s.low)
instance (s : Scenario) (p : ℕ) : Decidable (allowedSimple s p) :=
  inferInstanceAs (Decidable (p%3=1 ∧ (p∈pivots → p∈s.low)))

def screenedWide (p : ℕ) : Bool := screened p && ([113,127,131,137,139] : List ℕ).all (fun q => p%q != 0 || p == q)

theorem prime_screened_wide {p : ℕ} (hp : p.Prime) : screenedWide p = true := by
  simp only [screenedWide, prime_screened hp, Bool.true_and, List.all_eq_true]
  intro q hq
  by_cases hr : p%q=0
  · have hq1 : ∀ z ∈ ([113,127,131,137,139] : List ℕ), z ≠ 1 := by decide
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hr) with h | h
    · exact False.elim (hq1 _ hq h)
    · simp [h]
  · simp [hr]

def donorBonus (s : Scenario) (p : ℕ) : ℚ :=
  if screenedWide p = true ∧ 5 ≤ p ∧ p < 20000 then
    max 1 (max ((1+1/(p:ℚ)^(allowance s p))/base2)
      (if allowedSimple s p then (1+1/(p:ℚ))/(base2^(simpleCost p)*charge^(slots s p)) else 1))
  else 1

theorem donorBonus_ge_one (s : Scenario) (p : ℕ) : 1 ≤ donorBonus s p := by
  unfold donorBonus
  split <;> simp

theorem base2_one : 1 ≤ base2 := by norm_num [base2]
theorem charge_one : 1 ≤ charge := by norm_num [charge]

theorem all_tickets {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∑ p ∈ n.primeFactors.erase 2, tickets (actual n) p (n.factorization p) ≤ limit (actual n) := by
  let L := (actual n).low
  let T := n.primeFactors.erase 2
  have count (p : ℕ) : tickets (actual n) p (n.factorization p) =
      ∑ ℓ ∈ L, if n.factorization p = 1 ∧ ℓ∣p+1 then 1 else 0 := by
    by_cases he : n.factorization p=1 <;> simp [tickets, slots, he, L, Finset.sum_boole]
  change (∑ p ∈ T, _) ≤ ∑ ℓ ∈ L, cap ℓ
  rw [Finset.sum_congr rfl (fun p _ => count p), Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ℓ hℓ
  have hl := (mem_low ℓ n).mp hℓ
  have prime : ∀ k ∈ pivots, k.Prime ∧ k≠2 := by decide
  rw [Finset.sum_boole]
  exact (simple_donor_budget h (prime _ hl.1).1 (prime _ hl.1).2).trans hl.2

theorem donor_local {p n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n)
    (hmem : p∈n.primeFactors.erase 2) :
    1+1/(p:ℚ)^n.factorization p ≤ donorBonus (actual n) p *
      (base2^((1+p^n.factorization p).factorization 2) * charge^(tickets (actual n) p (n.factorization p))) := by
  have hp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hmem)
  have hp5 := large_odd_prime h3 hmem
  have he := factor_pos (Finset.mem_of_mem_erase hmem)
  have hp1 : (1:ℚ) ≤ p := by exact_mod_cast (show 1≤p by omega)
  have bp : (0:ℚ)<base2 := by norm_num [base2]
  have bpc : (0:ℚ)<charge := by norm_num [charge]
  let s := actual n
  let e := n.factorization p
  let c := (1+p^e).factorization 2
  change 1+1/(p:ℚ)^e ≤ donorBonus s p * (base2^c * charge^(tickets s p e))
  have bmin : base2 ≤ base2^c := by simpa [c] using pow_le_pow_right₀ base2_one (cost_pos (e:=e) hp (by omega))
  have fc : base2 ≤ base2^c * charge^(tickets s p e) := bmin.trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ charge_one))
  have gc := (by norm_num : (0:ℚ)≤1).trans (donorBonus_ge_one s p)
  by_cases hL : p < 20000
  · have good : screenedWide p=true ∧ 5 ≤ p ∧ p<20000 := ⟨prime_screened_wide hp,hp5,hL⟩
    by_cases h1 : e=1
    · have hA : allowedSimple s p := by
        refine ⟨simple_residue h h3 (Finset.mem_of_mem_erase hmem) h1, fun hx => (mem_low p n).mpr ⟨hx,?_⟩⟩
        change e ≤ cap p
        simp [h1,cap]; split <;> omega
      have hb : (1+1/(p:ℚ))/(base2^(simpleCost p)*charge^(slots s p)) ≤ donorBonus s p := by
        simp only [donorBonus,if_pos good,if_pos hA]; exact le_max_of_le_right (le_max_right _ _)
      have hc : simpleCost p ≤ c := by simpa [c,h1] using simpleCost_le hp (by omega)
      simpa only [h1,pow_one,tickets,if_true] using ((div_le_iff₀ (by positivity)).mp hb).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ base2_one hc)
          (by positivity : 0≤charge^(slots s p))) gc)
    · have rep : allowance s p ≤ e := by
        unfold allowance
        split
        · rename_i hh
          have hnot := hh.2
          obtain rfl := hh.1
          have hbig : ¬ n.factorization 5 ≤ 2 := fun ht => hnot ((mem_low 5 n).mpr ⟨by decide, by simpa [cap] using ht⟩)
          exact (five_exponent_cases h h3).resolve_left hbig
        · exact (show 2 ≤ e by unfold e at *; omega)
      have hb : (1+1/(p:ℚ)^(allowance s p))/base2 ≤ donorBonus s p := by
        simp only [donorBonus,if_pos good]; exact le_max_of_le_right (le_max_left _ _)
      calc 1+1/(p:ℚ)^e ≤ 1+1/(p:ℚ)^(allowance s p) := by gcongr
           _ ≤ _ := ((div_le_iff₀ bp).mp hb).trans (mul_le_mul_of_nonneg_left fc gc)
  · have hpL : (20000:ℚ) ≤ p := by exact_mod_cast (show 20000 ≤ p by omega)
    have hpow : (p:ℚ) ≤ (p:ℚ)^e := by simpa using pow_le_pow_right₀ hp1 he
    calc 1+1/(p:ℚ)^e ≤ 1+1/(20000:ℚ) := by gcongr; exact hpL.trans hpow
         _ = base2 := by norm_num [base2]
         _ ≤ _ := fc.trans (le_mul_of_one_le_left (by positivity) (donorBonus_ge_one s p))

end UnitaryCost
