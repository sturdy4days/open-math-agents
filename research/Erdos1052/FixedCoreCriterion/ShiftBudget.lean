import PrimeTerminal
import OrderedPrimeSum

/-! Binary expenditure in the unstripped raw balance equation of #6792, H3.
The prime-order comparison of OrderedPrimeSum and fixed-core valuation bound
of Terminal are reused. Subsets of simple primes need not be maximal fibers. -/
namespace RawShiftBudget
open Finset FixedCore TerminalBudget

theorem shift (p : ℕ) : 2^cost p * oddpart p = 1+p :=
  Nat.ordProj_mul_ordCompl_eq_self (1+p) 2

theorem fiber_injective {F : Finset ℕ} {d : ℕ} (same : ∀p∈F, oddpart p=d) :
    Set.InjOn cost (F : Set ℕ) := by
  intro p hp q hq e
  have u := shift p
  have v := shift q
  rw [same p hp,e] at u
  rw [same q hq] at v
  omega

theorem positive_cost {a c p : ℕ} (ha : 0<a) (pr : p.Prime ∧ ¬p∣2^a*c) :
    0 < cost p := by
  have ne : p≠2 := by
    rintro rfl
    exact pr.2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
  obtain ⟨m,eq⟩ := pr.1.odd_of_ne_two ne
  apply Nat.prime_two.factorization_pos_of_dvd (by omega)
  exact ⟨m+1,by omega⟩

theorem subset_budget {a c : ℕ} {S F : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*c) (bal : Balanced c a S) (sub : F⊆S) :
    (sigma c).factorization 2 + (S.card-F.card) + ∑p∈F,cost p ≤ a+1 := by
  have all := valuation_budget ha hc bal pr (Subset.rfl : S ⊆ S)
  have diff : (S\F).card ≤ ∑p∈S\F,cost p := by
    calc
      _ = ∑_p∈S\F, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun p hp => positive_cost ha (pr p (mem_sdiff.mp hp).1))
  rw [card_sdiff_of_subset sub] at diff
  have part := Finset.sum_sdiff (f:=cost) sub
  omega

theorem fiber_budget {a c d : ℕ} {S F : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*c) (bal : Balanced c a S)
    (sub : F⊆S) (same : ∀p∈F,oddpart p=d) :
    F.card*(F.card+1) + 2*((sigma c).factorization 2 + (S.card-F.card)) ≤ 2*(a+1) := by
  have bound := distinct_positive_costs (F.image cost) (by
    rintro _ he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    exact positive_cost ha (pr p (sub hp)))
  have inj := fiber_injective same
  rw [card_image_of_injOn inj, sum_image inj] at bound
  have all := subset_budget ha hc pr bal sub
  omega

theorem ordered_mersenne_budget {a c : ℕ} {S F : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*c) (bal : Balanced c a S) (sub : F⊆S)
    (pure : ∀p∈F,oddpart p=1) :
    (sigma c).factorization 2 + (S.card-F.card) +
      ∑i∈range F.card, Nat.nth Nat.Prime i ≤ a+1 := by
  have each : ∀e∈F.image cost,e.Prime := by
    rintro _ he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    exact prime_cost (pr p (sub hp)).1 (pure p hp)
  have costBound := PrimeDensity.initial_prime_sum_le _ each
  have inj := fiber_injective pure
  rw [card_image_of_injOn inj, sum_image inj] at costBound
  have raw := subset_budget ha hc pr bal sub
  omega

theorem mersenne_square {a c : ℕ} {S F : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*c) (bal : Balanced c a S) (sub : F⊆S)
    (pure : ∀p∈F,oddpart p=1) (ne : F.Nonempty) :
    (sigma c).factorization 2 + (S.card-F.card) + F.card^2 ≤ a := by
  have raw := subset_budget ha hc pr bal sub
  suffices F.card^2+1 ≤ ∑p∈F,cost p by omega
  by_cases h3 : 3∈F
  · have absent : 3 ∉ F.erase 3 := by simp
    have b := odd_cost_sum (F.erase 3) (fun s hs => (pr s (sub (mem_of_mem_erase hs))).1)
      (fun s hs => pure s (mem_of_mem_erase hs)) absent
    have e : cost 3 = 2 := by
      change (2^2 : ℕ).factorization 2 = 2
      rw [Nat.prime_two.factorization_pow,Finsupp.single_eq_same]
    rw [← insert_erase h3, card_insert_of_notMem absent,sum_insert absent, e]
    nlinarith
  · have b := odd_cost_sum F (fun p hp => (pr p (sub hp)).1) pure h3
    have pos := card_pos.mpr ne
    nlinarith

theorem odd_mersenne_square {a c : ℕ} {S F : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*c) (bal : Balanced c a S) (sub : F⊆S)
    (pure : ∀p∈F,oddpart p=1) (no3 : 3∉F) :
    (sigma c).factorization 2 + (S.card-F.card) + F.card*(F.card+2) ≤ a+1 := by
  have raw := subset_budget ha hc pr bal sub
  have b := odd_cost_sum F (fun p hp => (pr p (sub hp)).1) pure no3
  omega

#print axioms ordered_mersenne_budget
#print axioms mersenne_square
#print axioms odd_mersenne_square
#print axioms fiber_budget
end RawShiftBudget
