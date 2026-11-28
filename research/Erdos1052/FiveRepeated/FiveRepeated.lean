import SmallFourChecks
import SmallFourSound
import FourSupportRatio
import FourSupportEleven
import SupportExclusion

/-! Two repeated odd primes outside the three-prime set, and five repeated primes in the 17-branch. -/
namespace ThreeFree17
open Finset
set_option maxRecDepth 4500

theorem small_certificate_exists {r : ℕ} (pr : r.Prime) (big : 5<r) (small : r<67)
    (z17 : 17≠r) (z29 : 29≠r) : ∃ a b : ℕ,smallCertificate r a b := by
  have all : (List.range 67).all (fun i => decide
    ((5 < i ∧ i.minFac=i ∧ 17≠i ∧ 29≠i) → i∈([7,11,13,19,23,31,37,41,43,47,53,59,61]:List ℕ)))=true := by decide +kernel
  have h := (of_decide_eq_true (List.all_eq_true.mp all r (List.mem_range.mpr small)))
    ⟨big,(Nat.prime_def_minFac.mp pr).2,z17,z29⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,_,checked7⟩
  · exact ⟨_,_,checked11⟩
  · exact ⟨_,_,checked13⟩
  · exact ⟨_,_,checked19⟩
  · exact ⟨_,_,checked23⟩
  · exact ⟨_,_,checked31⟩
  · exact ⟨_,_,checked37⟩
  · exact ⟨_,_,checked41⟩
  · exact ⟨_,_,checked43⟩
  · exact ⟨_,_,checked47⟩
  · exact ⟨_,_,checked53⟩
  · exact ⟨_,_,checked59⟩
  · exact ⟨_,_,checked61⟩

theorem no_fourth_supported {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n)
    (pr : r.Prime) (big : 5<r) (z17 : 17≠r) (z29 : 29≠r) (sq : r^2∣n)
    (support : ∀p, p.Prime → p≠2 → p^2∣n → p∈({5,17,29,r}:Finset ℕ)) : False := by
  by_cases high : 67≤r
  · exact no_four_supported_unitary hn h3 pr high sq support (high_leaf_bound high)
  obtain ⟨a,b,cert⟩ := small_certificate_exists pr big (by omega) z17 z29
  have out : r∉({2,5,17,29}:Finset ℕ) := by simp only [mem_insert,mem_singleton,not_or]; omega
  by_cases eleven : r=11
  · subst r
    obtain ⟨L,hl,balance⟩ := eleven_support_inequality hn h3 sq support
    have bound := small_check_sound big out cert L hl
    simp only [classGain,repeatedRatio] at bound
    norm_num at balance bound
    linarith
  · obtain ⟨L,hl,balance⟩ := four_support_inequality hn h3 pr big z17 z29 sq support
    have bound := small_check_sound big out cert L hl
    simp only [classGain,if_neg eleven,repeatedRatio] at bound
    linarith

theorem another_repeated_outside {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : ¬3∣n) (pr : r.Prime) (odd : r≠2) (sq : r^2∣n)
    (out : r∉({5,17,29}:Finset ℕ)) :
    ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q^2∣n ∧ q∉({5,17,29,r}:Finset ℕ) := by
  have r3 : r≠3 := by rintro rfl; exact h3 ((dvd_pow_self 3 (by decide : (2:ℕ)≠0)).trans sq)
  have big : 5<r := by
    have two := pr.two_le
    have r5 : r≠5 := by intro h; subst r; exact out (by decide)
    have r4 : r≠4 := by intro h; subst r; exact (by decide : ¬Nat.Prime 4) pr
    omega
  have not17 : 17≠r := by rintro rfl; exact out (by decide)
  have not29 : 29≠r := by rintro rfl; exact out (by decide)
  by_contra! no
  exact no_fourth_supported hn h3 pr big not17 not29 sq (fun p pp p2 hd=>no p pp p2 hd)

theorem two_repeated_outside {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n) :
    ∃ p q : ℕ, p≠q ∧ p.Prime ∧ p≠2 ∧ p^2∣n ∧ p∉({5,17,29}:Finset ℕ) ∧
      q.Prime ∧ q≠2 ∧ q^2∣n ∧ q∉({5,17,29}:Finset ℕ) := by
  obtain ⟨p,pp,p2,pd,po⟩ := repeated_prime_outside hn h3
  obtain ⟨q,qp,q2,qd,qo⟩ := another_repeated_outside hn h3 pp p2 pd po
  have ne : p≠q := by rintro rfl; exact qo (by simp)
  have qout : q∉({5,17,29}:Finset ℕ) := by
    simp only [mem_insert,mem_singleton,not_or] at qo ⊢
    tauto
  exact ⟨p,q,ne,pp,p2,pd,po,qp,q2,qd,qout⟩

theorem five_repeated_of_exponent17 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h17 : 17∈S)
    (e : n.factorization 17 % 4=2) : 5≤S.card := by
  have h17n := (dvd_pow_self 17 (by decide : (2:ℕ)≠0)).trans ((hS 17).mp h17).2.2
  obtain ⟨h5,h29⟩ := seventeen_forces_five_twenty_nine hn h3 h17n e
  obtain ⟨p,q,ne,pp,p2,pd,po,qp,q2,qd,qo⟩ := two_repeated_outside hn h3
  have base : ({5,17,29}:Finset ℕ)⊆S := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact (hS 5).mpr ⟨by decide,by decide,h5⟩
    · exact h17
    · exact (hS 29).mpr ⟨by decide,by decide,h29⟩
  have sub : insert p (insert q ({5,17,29}:Finset ℕ))⊆S :=
    insert_subset ((hS p).mpr ⟨pp,p2,pd⟩) (insert_subset ((hS q).mpr ⟨qp,q2,qd⟩) base)
  have card := card_le_card sub
  have pno : p∉insert q ({5,17,29}:Finset ℕ) := by simp [ne,po]
  simpa [card_insert_of_notMem pno,card_insert_of_notMem qo] using card

#print axioms two_repeated_outside
#print axioms five_repeated_of_exponent17
end ThreeFree17
