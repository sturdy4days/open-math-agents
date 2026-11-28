import PrimeRows

/-! The 1040 trial-division candidates with least allowable component below 17978 bound the odd part. -/
namespace UnitaryCost.WeightedSize

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 8192

def leastComponent (p : ℕ) : ℕ := if p%3=1 then p else p^2

def firstList : List ℕ := ((List.range 180).flatMap primeRow).filter (fun p => leastComponent p<17978)

theorem firstList_sorted : firstList.IsChain (· < ·) := by decide +kernel

theorem firstList_nodup : firstList.Nodup := (List.isChain_iff_pairwise.mp firstList_sorted).nodup

def firstPrimes : Finset ℕ := ⟨(firstList : Multiset ℕ),firstList_nodup⟩

theorem first_card : firstPrimes.card = 1040 := by
  change firstList.length = 1040
  decide +kernel

theorem first_product : (∏ p ∈ firstPrimes, leastComponent p) = (firstList.map leastComponent).prod := by
  change ((firstList : Multiset ℕ).map leastComponent).prod = (firstList.map leastComponent).prod
  rfl

theorem numerical_size : 10^4353 < 2^1480*(firstList.map leastComponent).prod := by decide +kernel

theorem small_mem {p : ℕ} (hp : p.Prime) (h5 : 5≤p) (hs : leastComponent p<17978) : p∈firstPrimes := by
  have le : p ≤ leastComponent p := by
    unfold leastComponent
    split <;> first | exact le_rfl | exact Nat.le_self_pow (by decide) _
  have hr : p<18000 := by omega
  change p∈firstList
  apply List.mem_filter.mpr
  refine ⟨?_,by simpa using hs⟩
  refine List.mem_flatMap.mpr ⟨p/100, List.mem_range.mpr (by omega), ?_⟩
  have row := primeRows_certified (⟨p/100,by omega⟩ : Fin 200)
  change primeRow (p/100) = candidateBlock (p/100) at row
  rw [row]
  apply List.mem_filter.mpr
  exact ⟨List.mem_map.mpr ⟨p%100, List.mem_range.mpr (by omega),by omega⟩,
    by simp [candidate,h5,show p<20000 by omega,prime_screened_wide hp]⟩

theorem first_lt {p : ℕ} (hp : p∈firstPrimes) : leastComponent p<17978 := by
  change p ∈ firstList at hp
  exact of_decide_eq_true (List.mem_filter.mp hp).2

private theorem split_product (s t : Finset ℕ) :
    (∏ p ∈ s, leastComponent p) = (∏ p ∈ s\t, leastComponent p)*(∏ p ∈ s∩t, leastComponent p) := by
  have H : Disjoint (s\t) (s∩t) := Finset.disjoint_left.mpr fun _ hp hpt =>
    (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mp hpt).2
  rw [←Finset.prod_union H]
  congr 1
  ext p
  simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
  tauto

theorem smallest_product {T : Finset ℕ} (hc : 1040 ≤ T.card) (hT : ∀p∈T, p.Prime ∧ 5≤p) :
    (∏ p ∈ firstPrimes,leastComponent p) ≤ ∏ p ∈ T,leastComponent p := by
  let A := firstPrimes
  have hd : (A\T).card ≤ (T\A).card := by
    have h1 := Finset.card_sdiff_add_card_inter A T
    have h2 := Finset.card_sdiff_add_card_inter T A
    rw [Finset.inter_comm T A] at h2
    have hA : A.card = 1040 := first_card
    omega
  have leA : (∏ p ∈ A\T, leastComponent p) ≤ 17978^(A\T).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun p hp => (first_lt (Finset.mem_sdiff.mp hp).1).le
  have leT : 17978^(T\A).card ≤ ∏ p ∈ T\A,leastComponent p := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod'
    intro p hp
    obtain ⟨hpt,hpa⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨pr,gt⟩ := hT p hpt
    exact le_of_not_gt (fun hlt => hpa (small_mem pr gt hlt))
  change (∏ p ∈ A,leastComponent p) ≤ ∏ p ∈ T,leastComponent p
  rw [split_product A T,split_product T A,Finset.inter_comm T A]
  exact Nat.mul_le_mul_right _ (leA.trans ((Nat.pow_le_pow_right (by decide) hd).trans leT))

theorem size_from_bounds {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n)
    (ha : 1480 ≤ n.factorization 2) (hc : 1040 ≤ (n.primeFactors.erase 2).card) : 10^4353 < n := by
  let T := n.primeFactors.erase 2
  have hpr := smallest_product hc (fun _ hp => ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp),large_odd_prime h3 hp⟩)
  have hn := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self h.2.ne'
  rw [←Finset.mul_prod_erase _ _ (two_mem h)] at hn
  have hnumer := numerical_size
  rw [← first_product] at hnumer
  calc 10^4353 < 2^1480*(∏ p ∈ firstPrimes,leastComponent p) := hnumer
       _ ≤ 2^n.factorization 2*(∏ p ∈ T,leastComponent p) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ha) hpr
       _ ≤ 2^n.factorization 2*(∏ p ∈ T,p^n.factorization p) := by
         apply Nat.mul_le_mul_left
         apply Finset.prod_le_prod'
         intro p hp
         have hpf : p∈n.primeFactors := Finset.mem_of_mem_erase hp
         have he := factor_pos hpf
         unfold leastComponent
         split
         · exact Nat.le_self_pow he.ne' _
         · rename_i hr
           have h1 : n.factorization p ≠ 1 := fun eq => hr (simple_residue h h3 hpf eq)
           exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hpf).pos (by omega)
       _ = n := hn

end UnitaryCost.WeightedSize
