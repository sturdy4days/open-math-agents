import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1

/-! Forced prime intervals on balanced unitary-perfect supports.
The fixed-core bounds below use the successor and factorization lemmas from reductions
39994 (DPS0340), 40822 (sobrien032) and 6792 (Dugongue).
-/

namespace UnitaryForkAnchorProof

namespace Borrowed.PrimeShift

theorem odd_child_lt {x y : ℕ} (hx : 2 < x) (hxo : Odd x) (hyo : Odd y)
    (hd : x ∣ 1 + y) : x < y := by
  obtain ⟨k, hk⟩ := hd
  by_contra! hxy
  have hk2 : k < 2 := by
    by_contra! hh
    have := Nat.mul_le_mul_left x hh
    omega
  obtain ⟨i, hi⟩ := hxo
  obtain ⟨j, hj⟩ := hyo
  interval_cases k <;> simp_all
  omega

end Borrowed.PrimeShift

namespace FixedCore

open Finset

def sigma (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)

def supply (c : ℕ) (F : Finset ℕ) : ℕ := sigma c * ∏ p ∈ F, (1 + p)

abbrev Balanced (c a : ℕ) (S : Finset ℕ) :=
  sigma (2^a*c) * (∏ p ∈ S, (1+p)) = (2*(2^a*c)) * ∏ p ∈ S, p

theorem sigma_pos (c : ℕ) : 0 < sigma c := by
  apply prod_pos; intro p _; positivity

theorem sigma_dvd {c a : ℕ} (hc : Odd c) : sigma c ∣ sigma (2^a*c) := by
  have nz : 2^a*c ≠ 0 := mul_ne_zero (by positivity) hc.pos.ne'
  have sub : c.primeFactors ⊆ (2^a*c).primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.dvd_of_mem_primeFactors hp).trans (dvd_mul_left _ _),nz⟩
  have eq : sigma c = ∏ p ∈ c.primeFactors, (1+p^(2^a*c).factorization p) := by
    apply prod_congr rfl
    intro p hp
    have ne : 2 ≠ p := by
      rintro rfl
      obtain ⟨k,hk⟩ := hc
      have := Nat.dvd_of_mem_primeFactors hp
      omega
    rw [Nat.factorization_mul (Nat.two_pow_pos a).ne' hc.pos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne (Ne.symm ne), zero_add]
  rw [eq]
  exact Finset.prod_dvd_prod_of_subset _ _ _ sub

theorem supply_dvd {a c : ℕ} {S F : Finset ℕ} (hc : Odd c) (bal : Balanced c a S) (sub : F ⊆ S) :
    supply c F ∣ (2*(2^a*c)) * ∏ p ∈ S, p := by
  rw [←bal]; exact Nat.mul_dvd_mul (sigma_dvd hc) (Finset.prod_dvd_prod_of_subset _ _ _ sub)

theorem forced {a c q : ℕ} {S F : Finset ℕ} (hc : Odd c) (bal : Balanced c a S)
    (pr : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c) (sub : F ⊆ S)
    (hq : q.Prime) (ne : q ≠ 2) (outside : ¬q ∣ c) (d : q ∣ supply c F) : q ∈ S := by
  have two : ¬q ∣ 2 := fun h => ne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have core : ¬q ∣ 2*(2^a*c) := by
    rw [hq.dvd_mul, hq.dvd_mul]; exact fun h => h.elim two (fun t => t.elim (fun x => two (hq.dvd_of_dvd_pow x)) outside)
  have last := (hq.dvd_mul.mp (d.trans (supply_dvd hc bal sub))).resolve_left core
  obtain ⟨p,hp,qd⟩ := (hq.prime.dvd_finsetProd_iff _).mp last
  rwa [(Nat.prime_dvd_prime_iff_eq hq (pr p hp).1).mp qd]

theorem allowance {a c q : ℕ} {S F : Finset ℕ} (hc : Odd c) (bal : Balanced c a S)
    (pr : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c) (sub : F ⊆ S) (ne : q ≠ 2) :
    (supply c F).factorization q ≤ if q ∣ c then c.factorization q else 1 := by
  classical
  have su : supply c F ≠ 0 := mul_ne_zero (sigma_pos c).ne' (prod_ne_zero_iff.mpr (fun x _ => by omega))
  have nz : ∀ p ∈ S, p ≠ 0 := fun p hp => (pr p hp).1.ne_zero
  have b0 : 2*(2^a*c) ≠ 0 := by positivity [hc.pos]
  have rhs := (Nat.factorization_le_iff_dvd su (mul_ne_zero b0 (prod_ne_zero_iff.mpr nz))).mpr (supply_dvd hc bal sub) q
  rw [Nat.factorization_mul b0 (prod_ne_zero_iff.mpr nz), Finsupp.add_apply,
    Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) (mul_ne_zero (Nat.two_pow_pos a).ne' hc.pos.ne'),
    Finsupp.add_apply, Nat.factorization_mul (Nat.two_pow_pos a).ne' hc.pos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Nat.prime_two.factorization, Finsupp.single_eq_of_ne ne,
    Finsupp.single_eq_of_ne ne, Nat.factorization_prod nz, Finsupp.finsetSum_apply] at rhs
  have sum : (∑ p ∈ S, p.factorization q) = if q ∈ S then 1 else 0 := by
    rw [sum_congr rfl (fun p hp => by rw [(pr p hp).1.factorization, Finsupp.single_apply])]
    exact sum_ite_eq' S q (fun _ => 1)
  rw [sum] at rhs
  by_cases cd : q ∣ c
  · have absent : q ∉ S := fun mem => (pr q mem).2 (dvd_mul_of_dvd_right cd _)
    simpa [cd,absent] using rhs
  · rw [if_neg cd]; rw [Nat.factorization_eq_zero_of_not_dvd cd] at rhs
    split at rhs <;> omega

end FixedCore

namespace Borrowed.Graham

namespace Graham1052

theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

end Graham1052

end Borrowed.Graham

namespace Borrowed.FixedCore

open scoped BigOperators

theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) =
      (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) := by
  have hb : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨i, hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0, Nat.prime_two.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hfac]
  simp only [if_true, h2val, add_zero, Nat.add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

theorem factorization_prime_prod {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (q : ℕ) :
    (∏ p ∈ S, p).factorization q = if q ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod (fun p hp => (hS p hp).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by rw [(hS p hp).factorization, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

end Borrowed.FixedCore

namespace FixedCore

open Finset Borrowed.FixedCore

def seeded (g c : ℕ) (F : Finset ℕ) : ℕ := g * supply c F

theorem seeded_dvd {g a c : ℕ} {S F : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (gd : g ∣ 2^a+1) (bal : Balanced c a S) (sub : F ⊆ S) :
    seeded g c F ∣ (2*(2^a*c)) * ∏ p ∈ S, p := by
  rw [←bal]
  have split : sigma (2^a*c) = (2^a+1)*sigma c := sigma_power_two_times ha hc
  rw [split]
  simpa only [seeded,supply,mul_assoc] using Nat.mul_dvd_mul (Nat.mul_dvd_mul_right gd (sigma c))
    (Finset.prod_dvd_prod_of_subset F S (fun x => 1+x) sub)

theorem partial_ratio {a c : ℕ} {F S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (bal : Balanced c a S) (pr : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c) (sub : F ⊆ S) :
    supply c F < 2*c*(∏ p ∈ F, p) := by
  classical
  let T := S \ F
  have parts (f : ℕ → ℕ) : (∏ p ∈ T, f p) * (∏ p ∈ F, f p) = ∏ p ∈ S, f p := prod_sdiff sub
  have tp : 0 < ∏ p ∈ T, p := prod_pos (fun p h => (pr p (mem_sdiff.mp h).1).1.pos)
  have fp : 0 < ∏ p ∈ F, p := prod_pos (fun p h => (pr p (sub h)).1.pos)
  have grow : (∏ p ∈ T, p) ≤ (∏ p ∈ T, (1+p)) := prod_le_prod' (fun p _ => by omega)
  by_contra! bad
  have h := Nat.mul_le_mul bad grow
  have pos : 0 < (2*c*(∏ p ∈ F, p))*(∏ p ∈ T, p) := by positivity [hc.pos]
  have strict := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (2^a)) pos
  have limit := Nat.mul_le_mul_left (2^a+1) h
  unfold Balanced at bal
  rw [show sigma (2^a*c) = (2^a+1)*sigma c from sigma_power_two_times ha hc,
    ←parts (fun p => 1+p), ←parts (fun p => p)] at bal
  change _ = _ * ((∏ p ∈ T,p)*(∏ p ∈ F,p)) at bal
  unfold supply at limit
  nlinarith only [bal,strict,limit]

end FixedCore

namespace FixedCore

open Finset Borrowed.FixedCore

theorem seeded_allowance {g a c q : ℕ} {S F : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (gd : g ∣ 2^a+1) (bal : Balanced c a S) (pr : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c)
    (sub : F ⊆ S) (ne : q ≠ 2) :
    (seeded g c F).factorization q ≤ if q ∣ c then c.factorization q else 1 := by
  classical
  have gp : 0 < g := Nat.pos_of_dvd_of_pos gd (by positivity)
  have sp : seeded g c F ≠ 0 :=
    mul_ne_zero gp.ne' (mul_ne_zero (sigma_pos c).ne' (prod_ne_zero_iff.mpr (fun x _ => by omega)))
  have b0 : 2*(2^a*c) ≠ 0 := by positivity [hc.pos]
  have ps0 : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.mpr (fun p h => (pr p h).1.ne_zero)
  have d := seeded_dvd ha hc gd bal sub
  have rhs := (Nat.factorization_le_iff_dvd sp (mul_ne_zero b0 ps0)).mpr d q
  rw [Nat.factorization_mul b0 ps0, Finsupp.add_apply, factorization_prime_prod (fun x h => (pr x h).1),
    Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) (mul_ne_zero (Nat.two_pow_pos a).ne' hc.pos.ne'),
    Finsupp.add_apply, Nat.factorization_mul (Nat.two_pow_pos a).ne' hc.pos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Nat.prime_two.factorization, Finsupp.single_eq_of_ne ne,
    Finsupp.single_eq_of_ne ne] at rhs
  by_cases cd : q ∣ c
  · have absent : q ∉ S := fun mem => (pr q mem).2 (dvd_mul_of_dvd_right cd _)
    simpa [cd,absent] using rhs
  · rw [if_neg cd]; rw [Nat.factorization_eq_zero_of_not_dvd cd] at rhs
    split at rhs <;> omega

end FixedCore

namespace FixedCore.ParityLedger

open Finset

def residueTwo (T : Finset ℕ) := T.filter (fun p => p%3=2)

def exceptional (S : Finset ℕ) := S.filter (fun s => s%3=1 ∧ Even ((1+s).factorization 2))

def rootUse (a c p : ℕ) := (2^a+1).factorization p + (sigma c).factorization p

theorem shift_capacity {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c) (bal : Balanced c a S)
    (pr : ∀ p∈S, p.Prime ∧ ¬p∣2^a*c) {p : ℕ} (p2 : p≠2) :
    rootUse a c p + (∑ s∈S,(1+s).factorization p) ≤ if p∣c then c.factorization p else 1 := by
  have h := seeded_allowance ha hc (dvd_refl (2^a+1)) bal pr (Subset.rfl : S ⊆ S) p2
  rw [seeded,supply,Nat.factorization_mul (by positivity)
      (mul_ne_zero (sigma_pos c).ne' (prod_ne_zero_iff.mpr (fun s _ => by omega))), Finsupp.add_apply,
    Nat.factorization_mul (sigma_pos c).ne' (prod_ne_zero_iff.mpr (fun s _ => by omega)),
    Finsupp.add_apply,Nat.factorization_prod (fun s (_ : s ∈ S) => (by omega : 1+s≠0)),
    Finsupp.finsetSum_apply] at h
  simpa only [rootUse,Nat.add_assoc] using h

theorem accounting {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (bal : Balanced c a S) (pr : ∀ p∈S, p.Prime ∧ ¬p∣2^a*c)
    (oddS : ∀ p∈S, p≠2)
    (carriers : ∀ s∈exceptional S, ∃ p, p.Prime ∧ p∣1+s ∧ p≠2 ∧ p%3=2) :
    (exceptional S).card + (∑ p∈residueTwo c.primeFactors,rootUse a c p) +
      (∑ p∈residueTwo S,rootUse a c p) ≤
    (∑ p∈residueTwo c.primeFactors,c.factorization p) + (residueTwo S).card := by
  classical
  let C := residueTwo c.primeFactors
  let T := residueTwo S
  let weight (s : ℕ) := (∑ p∈C,(1+s).factorization p)+(∑ p∈T,(1+s).factorization p)
  have cover (s : ℕ) (hs : s∈exceptional S) : 1 ≤ weight s := by
    obtain ⟨p,hp,d,p2,pc⟩ := carriers s hs
    have pos := hp.factorization_pos_of_dvd (show 1+s≠0 by omega) d
    by_cases inc : p∣c
    · have m : p∈C := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,inc,hc.pos.ne'⟩,pc⟩
      have n := single_le_sum (f:=fun z => (1+s).factorization z) (fun z _ => Nat.zero_le _) m
      dsimp [weight]; omega
    · have mem := (mem_filter.mp hs).1
      have m : p∈S := by
        apply forced hc bal pr (singleton_subset_iff.mpr mem) hp p2 inc
        simpa [supply] using d.mul_left (sigma c)
      have m' : p∈T := mem_filter.mpr ⟨m,pc⟩
      have n := single_le_sum (f:=fun z => (1+s).factorization z) (fun z _ => Nat.zero_le _) m'
      dsimp [weight]; omega
  have low : (exceptional S).card ≤ (∑ p∈C, ∑ s∈S,(1+s).factorization p) +
    (∑ p∈T, ∑ s∈S,(1+s).factorization p) := calc
    _ = ∑ s∈exceptional S, 1 := by simp
    _ ≤ ∑ s∈exceptional S, weight s := sum_le_sum cover
    _ ≤ ∑ s∈S, weight s := sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := by dsimp only [weight]; rw [sum_add_distrib]; congr 1 <;> exact sum_comm
  have crows : (∑ p∈C, rootUse a c p)+(∑ p∈C, ∑ s∈S,(1+s).factorization p) ≤
      ∑ p∈C, c.factorization p := by
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have d := Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1
    have p2 : p≠2 := by rintro rfl; obtain ⟨v,hv⟩ := hc; omega
    simpa [d] using shift_capacity ha hc bal pr p2
  have trows : (∑ p∈T, rootUse a c p)+(∑ p∈T, ∑ s∈S,(1+s).factorization p) ≤ T.card := by
    rw [←sum_add_distrib]
    calc
      _ ≤ ∑ p∈T,1 := by
        apply sum_le_sum
        intro p hp
        have mem := (mem_filter.mp hp).1
        have d : ¬p∣c := fun v => (pr p mem).2 (dvd_mul_of_dvd_right v _)
        simpa [d] using shift_capacity ha hc bal pr (oddS p mem)
      _ = _ := by simp
  change (exceptional S).card + (∑ p∈C,rootUse a c p) + (∑ p∈T,rootUse a c p) ≤
    (∑ p∈C,c.factorization p) + T.card
  omega

end FixedCore.ParityLedger

namespace SuccessorLedger

open Borrowed.Graham.Graham1052

theorem oddPart_mod_three {s : ℕ} (res : s%3=1) (ev : Even ((1+s).factorization 2)) :
    ordCompl[2] (1+s) % 3 = 2 := by
  obtain ⟨k,hk⟩ := ev
  have pw : (2^((1+s).factorization 2):ℕ)%3=1 := by
    have e : (2:ℕ)^((1+s).factorization 2)=4^k := by
      rw [show (1+s).factorization 2=2*k by omega,pow_mul]; rfl
    have h := (show (4:ℕ) ≡ 1 [MOD 3] by decide).pow k
    simpa [e,Nat.ModEq] using h
  have whole := Nat.ordProj_mul_ordCompl_eq_self (1+s) 2
  change 2^((1+s).factorization 2) * ordCompl[2] (1+s) = 1+s at whole
  have eq := congrArg (fun n : ℕ => n%3) whole
  change (2^((1+s).factorization 2) * ordCompl[2] (1+s))%3 = (1+s)%3 at eq
  rw [Nat.mul_mod,pw,one_mul,Nat.mod_mod] at eq
  omega

theorem exists_carrier {s : ℕ} (res : s%3=1) (ev : Even ((1+s).factorization 2)) :
    ∃ p, p.Prime ∧ p∣1+s ∧ p≠2 ∧ p%3=2 := by
  obtain ⟨p,hp,pd,pr⟩ := exists_prime_mod3 _ (oddPart_mod_three res ev)
  refine ⟨p,hp,pd.trans (Nat.ordCompl_dvd _ _),?_,pr⟩
  rintro rfl
  exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+s≠0) pd

theorem count_two_mod_three_le (S : Finset ℕ) :
    (S.filter (fun s => s%3=2)).card ≤ ∑ s∈S, (1+s).factorization 3 := by
  calc
    _ = ∑ s∈S, (if s%3=2 then 1 else 0) := by
      simp
    _ ≤ _ := Finset.sum_le_sum (fun s _ => by
      split
      · exact Nat.Prime.factorization_pos_of_dvd (by decide : Nat.Prime 3) (by omega)
          (show 3 ∣ 1+s by omega)
      · exact Nat.zero_le _)

end SuccessorLedger

namespace LaterFork

open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1

abbrev core (a c : ℕ) := ∏ x ∈ (2^a*c).primeFactors, (1 + x^(2^a*c).factorization x)

abbrev balance (a c : ℕ) (S : Finset ℕ) :=
  core a c * (∏ x ∈ S, (1+x)) = (2*(2^a*c)) * ∏ x ∈ S, x

abbrev edge (S : Finset ℕ) (x y : ℕ) := y ∈ S ∧ y ∣ 1+x

def OnlySource (u : ℕ) (S : Finset ℕ) (x y : ℕ) : Prop :=
  x ∈ S ∧ edge S x y ∧ ¬y ∣ u ∧ ∀ w ∈ S, y ∣ 1+w → w=x

theorem onlySource_of_edge {a c x y : ℕ} {S : Finset ℕ}
    (pr : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c) (bal : balance a c S)
    (hx : x ∈ S) (hy : edge S x y) (hy2 : y ≠ 2) :
    OnlySource (core a c) S x y := by
  have noc : ¬y ∣ c := fun h => (pr y hy.1).2 (dvd_mul_of_dvd_right h _)
  have nosq := fun d => noc (odd_sq_dvd_lhs_dvd_core pr bal (pr y hy.1).1 hy2 d)
  have shifted : y ∣ ∏ s ∈ S, (1+s) := hy.2.trans (Finset.dvd_prod_of_mem _ hx)
  refine ⟨hx, hy, fun d => nosq (by simpa [pow_two] using Nat.mul_dvd_mul d shifted), ?_⟩
  intro w hw hwy
  by_contra diff
  have dw := Finset.dvd_prod_of_mem (fun s : ℕ => 1+s) (Finset.mem_erase.mpr ⟨diff,hw⟩ : w ∈ S.erase x)
  have ds : y*y ∣ ∏ s ∈ S, (1+s) := by
    rw [← Finset.mul_prod_erase S (fun s : ℕ => 1+s) hx]
    exact Nat.mul_dvd_mul hy.2 (hwy.trans dw)
  exact nosq (by simpa [pow_two] using ds.mul_left (core a c))

end LaterFork

namespace FixedCore.ParityLedger

open Finset

theorem uniform_ledger {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (bal : Balanced c a S) (pr : ∀ p∈S, p.Prime ∧ ¬p∣2^a*c) (oddS : ∀ p∈S,p≠2) :
    (exceptional S).card + (∑ p∈residueTwo c.primeFactors,rootUse a c p) +
      (∑ p∈residueTwo S,rootUse a c p) + rootUse a c 3 ≤
    (∑ p∈residueTwo c.primeFactors,c.factorization p) + (if 3∣c then c.factorization 3 else 1) := by
  have led := accounting ha hc bal pr oddS (fun s hs => by
    obtain ⟨_,res,ev⟩ := mem_filter.mp hs
    exact SuccessorLedger.exists_carrier res ev)
  have c3 := SuccessorLedger.count_two_mod_three_le S
  change (residueTwo S).card ≤ _ at c3
  have tot := shift_capacity ha hc bal pr (by decide : (3:ℕ)≠2)
  omega

end FixedCore.ParityLedger

namespace FixedCore.ParityLedger

open Finset

theorem joint_exception_account {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (bal : Balanced c a S) (pr : ∀ p∈S, p.Prime ∧ ¬p∣2^a*c) (oddS : ∀ p∈S,p≠2) :
    (S.filter (fun s => s%3≠1 ∨ Even ((1+s).factorization 2))).card +
      (∑ p∈residueTwo c.primeFactors,rootUse a c p) +
      (∑ p∈residueTwo S,rootUse a c p) + 2*rootUse a c 3 ≤
    (∑ p∈residueTwo c.primeFactors,c.factorization p) + 2*(if 3∣c then c.factorization 3 else 1)
      + (if 3∈S then 1 else 0) := by
  classical
  let E := S.filter (fun s => s%3≠1 ∨ Even ((1+s).factorization 2))
  let R : Finset ℕ := if 3∈S then {3} else ∅
  have sub : E ⊆ (exceptional S) ∪ (residueTwo S) ∪ R := by
    intro x hx
    obtain ⟨mem,ev⟩ := mem_filter.mp hx
    by_cases one : x%3=1
    · exact mem_union.mpr <| Or.inl <| mem_union.mpr <| Or.inl (mem_filter.mpr ⟨mem,one,ev.resolve_left (fun bad => bad one)⟩)
    by_cases two : x%3=2
    · exact mem_union.mpr <| Or.inl <| mem_union.mpr <| Or.inr (mem_filter.mpr ⟨mem,two⟩)
    have d : 3∣x := by omega
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (pr x mem).1).mp d
    subst x
    exact mem_union.mpr <| Or.inr (by simp [R,mem])
  have h1 := card_le_card sub
  have h2 := card_union_le (exceptional S) (residueTwo S)
  have h3 := card_union_le (exceptional S ∪ residueTwo S) R
  have cr : R.card = if 3∈S then 1 else 0 := by by_cases h : 3∈S <;> simp [R,h]
  have bound := uniform_ledger ha hc bal pr oddS
  have c3 := SuccessorLedger.count_two_mod_three_le S
  change (residueTwo S).card ≤ _ at c3
  have tot := shift_capacity ha hc bal pr (by decide : (3:ℕ)≠2)
  change E.card + _ + _ + _ ≤ _
  omega

theorem cofinite_regular {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (bal : Balanced c a S) (pr : ∀ p∈S, p.Prime ∧ ¬p∣2^a*c) (oddS : ∀ p∈S,p≠2) :
    (S.filter (fun s => s%3≠1 ∨ Even ((1+s).factorization 2))).card ≤
    (∑ p∈residueTwo c.primeFactors,c.factorization p) + 2*(if 3∣c then c.factorization 3 else 1)
      + (if 3∣c then 0 else 1) := by
  have h := joint_exception_account ha hc bal pr oddS
  by_cases d : 3∣c
  · have no3 : 3∉S := fun m => (pr 3 m).2 (dvd_mul_of_dvd_right d _)
    simp only [if_pos d,if_neg no3,add_zero] at h ⊢
    omega
  · simp only [if_neg d] at h ⊢
    split at h <;> omega

end FixedCore.ParityLedger

namespace TerminalBudget

open Finset FixedCore

def cost (s : ℕ) := (1+s).factorization 2

def oddpart (s : ℕ) := ordCompl[2] (1+s)

def Terminal (S : Finset ℕ) (s : ℕ) : Prop := ∀ q ∈ S, ¬q ∣ 1+s

theorem shift_cost {s : ℕ} (pure : oddpart s=1) : 2^cost s=1+s := by
  have cert := Nat.ordProj_mul_ordCompl_eq_self (1+s) 2
  change 2^cost s * oddpart s = 1+s at cert
  simpa [pure] using cert

theorem terminal_product_dvd {a c : ℕ} {S F : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (bal : Balanced c a S) (pr : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c) (sub : F ⊆ S)
    (term : ∀ p ∈ F, Terminal S p) :
    (∏ s ∈ F, oddpart s) ∣ c := by
  have seed := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha hc S bal
  have div : (∏ s ∈ F, oddpart s) ∣ c * ∏ s ∈ S,s :=
    ((Finset.prod_dvd_prod_of_subset F S oddpart sub).trans (dvd_mul_left _ _)).trans seed
  have cop : Nat.Coprime (∏ s ∈ F,oddpart s) (∏ p ∈ S,p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    apply Nat.Coprime.symm
    apply (pr p hp).1.coprime_iff_not_dvd.mpr
    intro d
    obtain ⟨s,hs,d⟩ := ((pr p hp).1.prime.dvd_finsetProd_iff oddpart).mp d
    exact term s hs p hp (d.trans (Nat.ordCompl_dvd ..))
  exact cop.dvd_of_dvd_mul_right div

end TerminalBudget

namespace TerminalBudget

open Finset FixedCore

theorem prime_cost {s : ℕ} (prime : s.Prime) (pure : oddpart s=1) : (cost s).Prime := by
  apply Nat.Prime.of_mersenne
  have he : mersenne (cost s)=s := by
    unfold mersenne
    rw [shift_cost pure]
    omega
  exact he.symm ▸ prime

end TerminalBudget

namespace TerminalBudget

open Finset FixedCore ArithmeticFunction

private theorem prod_impure_count (F : Finset ℕ) (nonpure : ∀ p ∈ F, oddpart p ≠ 1) :
    F.card ≤ cardFactors (∏ p ∈ F, oddpart p) := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert p F h ih =>
    have h0 (s : ℕ) : oddpart s ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1+s≠0)).ne'
    have lower : 0 < cardFactors (oddpart p) := by
      apply cardFactors_pos_iff_one_lt.mpr
      have := nonpure p (mem_insert_self ..)
      have := h0 p
      omega
    have bound := ih fun s hs => nonpure s (mem_insert_of_mem hs)
    rw [card_insert_of_notMem h,prod_insert h,cardFactors_mul (h0 p) (prod_ne_zero_iff.mpr (fun s _ => h0 s))]
    omega

theorem impure_le_core_multiplicity {a c : ℕ} {S F : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (bal : Balanced c a S) (pr : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c) (sub : F ⊆ S)
    (term : ∀ p ∈ F, Terminal S p) (nonpure : ∀ p ∈ F, oddpart p ≠ 1) :
    F.card ≤ cardFactors c := by
  have bound := prod_impure_count F nonpure
  obtain ⟨k,h⟩ := terminal_product_dvd ha hc bal pr sub term
  have k0 : k ≠ 0 := fun e => hc.pos.ne' (by simpa [e] using h)
  have t0 : (∏ s ∈ F, oddpart s) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun s _ => (Nat.ordCompl_pos 2 (by omega : 1+s ≠ 0)).ne')
  rw [h,cardFactors_mul t0 k0]
  omega

end TerminalBudget

namespace ClassSeven

open Finset FixedCore TerminalBudget

def parityBudget (c : ℕ) : ℕ :=
  (∑ p ∈ ParityLedger.residueTwo c.primeFactors, c.factorization p) +
    2*(if 3∣c then c.factorization 3 else 1) + (if 3∣c then 0 else 1)

def exceptionBudget (c h : ℕ) : ℕ := parityBudget c + h +
  (∑ p ∈ c.primeFactors,c.factorization p) + 2*(ArithmeticFunction.cardFactors c+h+1)

end ClassSeven

namespace ClassSeven

open Finset

theorem core_charge_budget {a c q : ℕ} {S C : Finset ℕ} (hc : Odd c)
    (pr : ∀ s∈S, s.Prime ∧ ¬s∣2^a*c) (bal : FixedCore.Balanced c a S)
    (sub : C⊆S) (hq : q∈c.primeFactors) :
    ∑ s∈C, (1+s).factorization q ≤ c.factorization q := by
  have d := Nat.dvd_of_mem_primeFactors hq
  have q2 : q≠2 := by
    rintro rfl
    obtain ⟨k,hk⟩ := hc
    omega
  have b := FixedCore.allowance hc bal pr sub q2
  rw [if_pos d,FixedCore.supply,Nat.factorization_mul (FixedCore.sigma_pos c).ne'
    (Finset.prod_ne_zero_iff.mpr (fun s _ => by omega)),Finsupp.add_apply,
      Nat.factorization_prod (fun s _ => by omega : ∀ s∈C,1+s≠0),Finsupp.finsetSum_apply] at b
  omega

theorem core_charges {a c : ℕ} {S C : Finset ℕ} (hc : Odd c)
    (pr : ∀ s∈S, s.Prime ∧ ¬s∣2^a*c) (bal : FixedCore.Balanced c a S)
    (sub : C⊆S) (charged : ∀ s∈C, ∃ q∈c.primeFactors, q∣1+s) :
    C.card ≤ ∑ q∈c.primeFactors, c.factorization q := by
  calc
    C.card = ∑ _s∈C, 1 := by simp
    _ ≤ ∑ s∈C, ∑ q∈c.primeFactors, (1+s).factorization q := by
      apply Finset.sum_le_sum
      intro s hs
      obtain ⟨q,mem,d⟩ := charged s hs
      have pos := (Nat.prime_of_mem_primeFactors mem).factorization_pos_of_dvd (by omega) d
      exact (show 1 ≤ (1+s).factorization q from pos).trans (Finset.single_le_sum (f:=fun r => (1+s).factorization r)
        (fun _ _ => Nat.zero_le _) mem)
    _ = ∑ q∈c.primeFactors, ∑ s∈C, (1+s).factorization q := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum (fun q hq => core_charge_budget hc pr bal sub hq)

end ClassSeven

namespace FixedCore

theorem half_child_shift {a c s q : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c) (bal : Balanced c a S)
    (pr : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2 ^ a * c) (hs : s ∈ S)
    (two : (1+s).factorization 2 = 1) (clean : ∀ p ∈ c.primeFactors, ¬p ∣ 1+s)
    (hq : q ∈ S) (dq : q ∣ 1+s) (sole : ∀ r ∈ S, r ∣ 1+s → r=q) : 1+s=2*q := by
  have qp := (pr q hq).1
  have q2 : q ≠ 2 := by
    rintro rfl
    exact (pr 2 hq).2 ((dvd_pow_self 2 ha.ne').trans (dvd_mul_right _ _))
  have qc : ¬q ∣ c := fun d => (pr q hq).2 (dvd_mul_of_dvd_right d _)
  have sub := Finset.singleton_subset_iff.mpr hs
  have cap := allowance hc bal pr sub q2
  rw [if_neg qc] at cap
  simp only [supply, Finset.prod_singleton, Nat.factorization_mul (sigma_pos c).ne'
    (show 1+s ≠ 0 by omega), Finsupp.add_apply] at cap
  have pos := qp.factorization_pos_of_dvd (show 1+s ≠ 0 by omega) dq
  have one : (1+s).factorization q = 1 := by omega
  apply Nat.factorization_inj (show 1+s ≠ 0 by omega) (mul_ne_zero (by decide : (2:ℕ)≠0) qp.ne_zero)
  ext p
  rw [Nat.factorization_mul (by decide : (2:ℕ)≠0) qp.ne_zero, Finsupp.add_apply,
    Nat.prime_two.factorization, qp.factorization, Finsupp.single_apply, Finsupp.single_apply]
  by_cases e2 : 2=p
  · subst p
    simpa [q2] using two
  by_cases eq : q=p
  · subst p
    simpa [e2] using one
  rw [if_neg e2, if_neg eq, zero_add]
  by_cases prime : p.Prime
  · apply Nat.factorization_eq_zero_of_not_dvd
    intro d
    have outside : ¬p ∣ c := fun pc => clean p (Nat.mem_primeFactors.mpr ⟨prime,pc,hc.pos.ne'⟩) d
    have mem := forced hc bal pr sub prime (Ne.symm e2) outside (by simpa [supply] using d.mul_left (sigma c))
    exact eq (sole p mem d).symm
  · exact Nat.factorization_eq_zero_of_not_prime _ prime

end FixedCore

namespace ClassSeven

open Finset FixedCore TerminalBudget

theorem cover_prefix_exceptions {c a h : ℕ} {S D : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (bal : Balanced c a S) (pr : ∀ p∈S,p.Prime ∧ ¬p∣2^a*c)
    (sub : D ⊆ S) (closed : ∀ s∈D, ∀ q∈S, q∣1+s → q∈D)
    (h7 : (D.filter (fun s => s%24=7)).card≤h)
    (term : ∀ T ⊆ D, (∀ s∈T, Terminal D s) → T.card ≤ ArithmeticFunction.cardFactors c + h + 1)
    (fork : ∀ B ⊆ D, (∀ s∈B, ∃ u∈D, ∃ v∈D, u≠v ∧ u∣1+s ∧ v∣1+s) →
      B.card ≤ ArithmeticFunction.cardFactors c + h + 1) :
    (D.filter (fun s => ¬ ∃ q∈D, s+1=2*q)).card ≤ exceptionBudget c h := by
  classical
  let P := D.filter (fun s => s%3≠1 ∨ Even ((1+s).factorization 2))
  let H := D.filter (fun s => s%24=7)
  let C := D.filter (fun s => ∃ p∈c.primeFactors,p∣1+s)
  let T := D.filter (Terminal D)
  let B := D.filter (fun s => ∃ u∈D, ∃ v∈D, u≠v ∧ u∣1+s ∧ v∣1+s)
  let E := D.filter (fun s => ¬ ∃ q∈D, s+1=2*q)
  have oddS (p) (mem : p∈S) : p≠2 := by
    rintro rfl
    exact (pr _ mem).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
  have pbound : P.card ≤ parityBudget c :=
    (card_le_card (filter_subset_filter _ sub)).trans (ParityLedger.cofinite_regular ha hc bal pr oddS)
  have hbound : H.card ≤ h := h7
  have cs : C ⊆ S := (filter_subset ..).trans sub
  have cbound := core_charges hc pr bal cs (fun s hs => (mem_filter.mp hs).2)
  have tbound := term T (filter_subset ..) (fun s hs => (mem_filter.mp hs).2)
  have bbound := fork B (filter_subset ..) (fun s hs => (mem_filter.mp hs).2)
  have inc : E ⊆ (((P ∪ H) ∪ C) ∪ T) ∪ B := by
    intro s hs
    obtain ⟨sm,bad⟩ := mem_filter.mp hs
    simp only [mem_union]
    by_contra! none
    obtain ⟨⟨⟨⟨np,nh⟩,nc⟩,nt⟩,nb⟩ := none
    have good : s%3=1 ∧ ¬ Even ((1+s).factorization 2) := by
      simpa [P,sm,not_or] using np
    have nh7 : s%24≠7 := by simpa [H,sm] using nh
    have clean : ∀ p∈c.primeFactors, ¬p∣1+s := by simpa [C,sm] using nc
    have nonterm : ¬Terminal D s := by simpa [T,sm] using nt
    obtain ⟨q,hq,dq⟩ : ∃ q∈D,q∣1+s := by simpa [Terminal] using nonterm
    have sole (r) (hr : r∈S) (dr : r∣1+s) : r=q := by
      by_contra diff
      exact nb (mem_filter.mpr ⟨sm,r,closed s sm r hr dr,q,hq,diff,dr,dq⟩)
    have one : (1+s).factorization 2=1 := by
      obtain ⟨j,hj⟩ := Nat.not_even_iff_odd.mp good.2
      by_contra ne
      have big : 3≤(1+s).factorization 2 := by omega
      have eight : 8∣1+s := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr big
      omega
    exact bad ⟨q,hq,by simpa [Nat.add_comm 1 s] using half_child_shift ha hc bal pr (sub sm) one clean (sub hq) dq sole⟩
  have cnt := card_le_card inc
  have u1 := card_union_le P H
  have u2 := card_union_le (P ∪ H) C
  have u3 := card_union_le ((P ∪ H) ∪ C) T
  have u4 := card_union_le (((P ∪ H) ∪ C) ∪ T) B
  change E.card ≤ _
  unfold exceptionBudget
  omega

end ClassSeven

namespace ForkProduct

theorem twice_child {x y : ℕ} (hx : Odd x) (hy : Odd y) (d : y ∣ 1 + x) :
    2 * y ≤ 1 + x := by
  have h2 : 2 ∣ 1 + x := by obtain ⟨k, hk⟩ := hx; exact ⟨k+1, by omega⟩
  exact Nat.le_of_dvd (by omega) <| (Nat.coprime_two_left.mpr hy).mul_dvd_of_dvd_of_dvd h2 d

end ForkProduct

namespace UnitaryForest

open Finset

open scoped BigOperators Classical

theorem cancel_potential {S P : Finset ℕ} (sub : P ⊆ S) (child : ℕ → ℕ)
    (map : ∀ p ∈ P, child p ∈ S) (inj : Set.InjOn child (P : Set ℕ))
    (w f : ℕ → ℚ) (wpos : ∀ q ∈ S, 0 ≤ w q) (fpos : ∀ q ∈ S, 0 < f q)
    (base : ∀ q ∈ S, w q ≤ f q)
    (step : ∀ p ∈ P, w (child p) * f p ≤ f (child p)) :
    ∏ q ∈ S, w q ≤ ∏ q ∈ S \ P, f q := by
  classical
  let C := P.image child
  have csub : C ⊆ S := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact map a ha
  have idW : (∏ p ∈ P, w (child p))=∏ q ∈ C, w q := (prod_image inj).symm
  have idF : (∏ p ∈ P, f (child p))=∏ q ∈ C, f q := (prod_image inj).symm
  have bounds : (∏ q ∈ C, w q) * (∏ p ∈ P, f p) ≤ ∏ q ∈ C, f q := by
    rw [←idW,←idF,←prod_mul_distrib]
    apply prod_le_prod
    · intro p hp
      exact mul_nonneg (wpos _ (map p hp)) (fpos _ (sub hp)).le
    · exact step
  have extra : (∏ q ∈ S \ C, w q) ≤ ∏ q ∈ S \ C, f q :=
    prod_le_prod (fun q h => wpos _ (mem_sdiff.mp h).1) (fun q h => base _ (mem_sdiff.mp h).1)
  have t := mul_le_mul bounds extra (prod_nonneg (fun q h => wpos _ (mem_sdiff.mp h).1))
    (prod_nonneg (fun q h => (fpos _ (csub h)).le))
  have parts (v : ℕ → ℚ) {T : Finset ℕ} (h : T ⊆ S) :
      (∏ q ∈ T, v q) * (∏ q ∈ S \ T, v q) = ∏ q ∈ S, v q := by
    rw [mul_comm,prod_sdiff h]
  have tp : (∏ q ∈ S, w q)*(∏ p ∈ P, f p) ≤ ∏ q ∈ S, f q := by
    rw [←parts w csub,←parts f csub]
    calc
      _ = ((∏ q ∈ C, w q)*(∏ p ∈ P, f p))*(∏ q ∈ S \ C, w q) := by ring
      _ ≤ _ := t
  rw [←parts f sub,mul_comm (∏ q ∈ P, f q)] at tp
  exact le_of_mul_le_mul_right tp (prod_pos (fun q h => fpos _ (sub h)))

def weight (T q : ℕ) : ℚ := if T < q then (q+1:ℚ)/q else 1

def potential (T q : ℕ) : ℚ := 1 + 2 / max (T:ℚ) (q-1:ℚ)

theorem potential_step {T q p : ℕ} (ht : 0 < T) (hq : 2 ≤ q) (h : 2*q ≤ p+1) :
    weight T q * potential T p ≤ potential T q := by
  have qle : q ≤ p := by omega
  have qt : (0:ℚ)<q := by exact_mod_cast (by omega : 0<q)
  have pt : (0:ℚ)<T := by exact_mod_cast ht
  have qbig : (1:ℚ)<q := by exact_mod_cast (show 1<q by omega)
  have q1 : (0:ℚ)<q-1 := sub_pos.mpr qbig
  have qr : (q:ℚ) ≤ p := by exact_mod_cast qle
  by_cases small : q ≤ T
  · rw [weight,if_neg (by omega),one_mul,potential,potential]
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_left (by norm_num) (lt_of_lt_of_le pt (le_max_left _ _))
    exact max_le_max_left _ (sub_le_sub_right qr 1)
  · have gt : (T:ℚ) ≤ q-1 := by
      have h : T+1≤q := by omega
      have hh : (T:ℚ)+1 ≤ q := by exact_mod_cast h
      linarith
    have gp : (T:ℚ) ≤ p-1 := gt.trans (sub_le_sub_right qr 1)
    have po : (0:ℚ)<p-1 := lt_of_lt_of_le pt gp
    have key : (2:ℚ)*q ≤ p+1 := by exact_mod_cast h
    rw [weight,if_pos (by omega),potential,potential,max_eq_right gp,max_eq_right gt]
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr key) (show (0:ℚ) ≤ q+1 by positivity)]

theorem tail_product {T : ℕ} (ht : 0 < T) {S P : Finset ℕ}
    (low : ∀ q ∈ S, 2 ≤ q) (sub : P ⊆ S) (child : ℕ → ℕ)
    (map : ∀ p ∈ P, child p ∈ S) (inj : Set.InjOn child (P : Set ℕ))
    (size : ∀ p ∈ P, 2*child p ≤ p+1) :
    ∏ q ∈ S, weight T q ≤ ∏ q ∈ S \ P, potential T q := by
  have ht' : (0:ℚ)<T := by exact_mod_cast ht
  apply cancel_potential sub child map inj
  · intro q hq
    unfold weight
    split <;> positivity
  · intro q hq
    have pos : (0:ℚ) < max (T:ℚ) (q-1:ℚ) := lt_of_lt_of_le ht' (le_max_left _ _)
    unfold potential
    positivity
  · intro q hq
    have hq2 := low _ hq
    have qr : (1:ℚ)<q := by exact_mod_cast (show 1<q by omega)
    by_cases small : q ≤ T
    · have pos : (0:ℚ) < max (T:ℚ) (q-1:ℚ) := lt_of_lt_of_le ht' (le_max_left _ _)
      simp only [weight,if_neg (by omega : ¬T<q),potential]
      linarith [div_nonneg (by norm_num : (0:ℚ)≤2) pos.le]
    · have qt : (T:ℚ)+1 ≤ q := by exact_mod_cast (show T+1≤q by omega)
      have d : (T:ℚ)≤q-1 := by linarith
      have pos : (0:ℚ)<q-1 := sub_pos.mpr qr
      have qq : (0:ℚ)<q := by linarith
      rw [weight,if_pos (by omega),potential,max_eq_right d]
      field_simp
      nlinarith
  · intro p hp
    exact potential_step ht (low _ (map _ hp)) (size _ hp)

end UnitaryForest

namespace FixedTail

open Finset

open OMA.R_Erdos1052_erdos_1052_R2_H2_R2

abbrev Balanced := LaterFork.balance

noncomputable def terminal (S : Finset ℕ) : Finset ℕ :=
  S.filter fun p => ∀ q∈S, ¬q ∣ 1+p

theorem terminal_mass {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (pr : ∀ p∈S,p.Prime ∧ ¬p ∣ 2^a*c) (bal : Balanced a c S) :
    (∏ p ∈ terminal S, ordCompl[2] (1+p)) ∣ c := by
  classical
  let L := terminal S
  have sub : L⊆S := filter_subset _ _
  have s := seed_divisibility ha hc S bal
  have prod : (∏p∈L, ordCompl[2] (1+p)) ∣ c * ∏ q∈S, q :=
    (prod_dvd_prod_of_subset _ _ _ sub).trans ((dvd_mul_left _ _).trans s)
  have cop : Nat.Coprime (∏p∈L, ordCompl[2] (1+p)) (∏q∈S,q) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    apply Nat.Coprime.symm
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    apply ((pr q hq).1.coprime_iff_not_dvd).mpr
    intro d
    exact (mem_filter.mp hp).2 q hq (d.trans (Nat.ordCompl_dvd _ _))
  exact cop.dvd_of_dvd_mul_right prod

noncomputable def nonMersenne (S : Finset ℕ) : Finset ℕ :=
  (terminal S).filter fun p => ordCompl[2] (1+p)≠1

theorem nonMersenne_budget {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (pr : ∀ p∈S,p.Prime ∧ ¬p ∣ 2^a*c) (bal : Balanced a c S) :
    3^(nonMersenne S).card ≤ c := by
  classical
  have sub : nonMersenne S ⊆ terminal S := filter_subset _ _
  have le := Nat.le_of_dvd hc.pos ((prod_dvd_prod_of_subset _ _ _ sub).trans (terminal_mass ha hc pr bal))
  apply le_trans _ le
  rw [←prod_const]
  apply prod_le_prod'
  intro p hp
  have pos := Nat.ordCompl_pos 2 (show 1+p ≠ 0 by omega)
  have diff := (mem_filter.mp hp).2
  have odd := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two (show 1+p≠0 by omega))
  obtain ⟨k,hk⟩ := odd
  omega

theorem terminal_tail {a c T : ℕ} {S : Finset ℕ} (hT : 0<T) (oddS : ∀x∈S,Odd x)
    (pr : ∀ p∈S,p.Prime ∧ ¬ p ∣ 2^a*c) (bal : Balanced a c S) :
    ∏ p∈S, UnitaryForest.weight T p ≤ ∏ p ∈ terminal S, UnitaryForest.potential T p := by
  classical
  let P := S \ terminal S
  have sub : P ⊆ S := sdiff_subset
  have ch (x : ℕ) (h : x ∈ P) : ∃ y ∈ S, y ∣ 1+x := by
    have n := (mem_sdiff.mp h).2
    by_contra! z
    exact n (mem_filter.mpr ⟨sub h,z⟩)
  let f := fun x => if hx : x∈P then (ch x hx).choose else 0
  have sp (x : ℕ) (h : x ∈ P) : f x ∈ S ∧ f x ∣ 1+x := by
    simpa [f,h] using (ch x h).choose_spec
  have uniq : Set.InjOn f P := by
    intro x hx y hy eq
    have m := sp x hx
    have n := sp y hy
    have ne : f x ≠ 2 := fun h => (oddS _ m.1).not_two_dvd_nat (h ▸ dvd_rfl)
    exact ((LaterFork.onlySource_of_edge pr bal (sub hx) m ne).2.2.2 y (sub hy) (eq ▸ n.2)).symm
  have L : S \ P = terminal S := by
    ext p
    have sub' : terminal S ⊆ S := filter_subset _ _
    simp only [P,mem_sdiff];constructor
    · tauto
    · intro h;exact ⟨sub' h,by tauto⟩
  rw [←L]
  exact UnitaryForest.tail_product hT (fun p hp => (pr p hp).1.two_le) sub f
    (fun p hp => (sp _ hp).1) uniq
    (fun p hp => by simpa only [Nat.add_comm 1 p] using ForkProduct.twice_child (oddS _ (sub hp)) (oddS _ (sp _ hp).1) (sp _ hp).2)

end FixedTail

namespace FixedTail

open Finset

theorem sum_half {E : Finset ℕ} : ∑ k∈E, (1/2:ℚ)^k ≤ 2 := by
  let N := E.sup id+1
  have sub : E ⊆ range N := by
    intro k hk
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hk))
  have h := sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => pow_nonneg (by norm_num : (0:ℚ)≤1/2) k)
  have geom (n : ℕ) : (∑ k∈range n, (1/2:ℚ)^k) = 2 - 2*(1/2)^n := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [sum_range_succ,ih,pow_succ]; ring
  rw [geom] at h
  linarith [pow_nonneg (by norm_num : (0:ℚ)≤1/2) N]

theorem sum_dyadic (K : ℕ) (E : Finset ℕ) :
    ∑ k∈E, (1/2:ℚ)^(max K k) ≤ (K+2:ℚ)*(1/2)^K := by
  classical
  let A := E.filter (fun k => k<K)
  let B := E \ A
  have sub : A ⊆ E := filter_subset _ _
  have size : A.card ≤ K := by
    have ss : A ⊆ range K := fun k hk => mem_range.mpr (mem_filter.mp hk).2
    simpa using card_le_card ss
  have small : (∑ k∈A, (1/2:ℚ)^max K k) ≤ (K:ℚ)*(1/2)^K := by
    calc _ = ∑ _k∈A, (1/2:ℚ)^K := sum_congr rfl fun k hk => by rw [max_eq_left (mem_filter.mp hk).2.le]
         _ = (A.card:ℚ)*(1/2)^K := by simp
         _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)
  have ge {k} (m : k∈B) : K≤k := by
    have h := mem_sdiff.mp m
    by_contra! lt
    exact h.2 (mem_filter.mpr ⟨h.1,lt⟩)
  have inj : Set.InjOn (fun k : ℕ => k-K) B := by
    intro k km q qm eq
    have a := ge km;have b := ge qm
    dsimp at eq;omega
  have shift : ∑ k∈B, (1/2:ℚ)^(k-K) ≤ 2 := by
    have h := sum_half (E:=B.image (fun k=>k-K))
    rwa [sum_image inj] at h
  have large : (∑ k∈B, (1/2:ℚ)^(max K k)) ≤ (1/2:ℚ)^K*2 := by
    calc _ = ∑ k∈B, (1/2:ℚ)^K*(1/2)^(k-K) := sum_congr rfl fun k hk => by
          rw [max_eq_right (ge hk),←pow_add,Nat.add_sub_of_le (ge hk)]
         _ = _ := by rw [mul_sum]
         _ ≤ _ := mul_le_mul_of_nonneg_left shift (by positivity)
  have h := add_le_add large small
  rw [show B = E \ A from rfl, sum_sdiff sub] at h
  linarith

theorem mersenne_gain {p K : ℕ} (hK : 2≤K) (hm : ordCompl[2] (1+p)=1) :
    (2:ℚ)/max ((2:ℚ)^K) (p-1:ℚ) ≤ 4*(1/2:ℚ)^max K ((1+p).factorization 2) := by
  let k := (1+p).factorization 2
  have unite : 2^k=1+p := by simpa [k, hm] using Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
  have op : (0:ℚ)<(2:ℚ)^K := by positivity
  have mpos : (0:ℚ) < max ((2:ℚ)^K) (p-1:ℚ) := op.trans_le (le_max_left _ _)
  rw [one_div,inv_pow,←div_eq_mul_inv]
  apply (div_le_div_iff₀ mpos (by positivity)).mpr
  by_cases ss : k≤K
  · rw [show max K ((1+p).factorization 2)=K from max_eq_left ss]
    linarith [le_max_left ((2:ℚ)^K) (p-1:ℚ)]
  · have big : 4≤2^k := (Nat.pow_le_pow_right (by decide : 0<2) (show 2≤k by omega))
    have ue : (2:ℚ)^k=1+p := by exact_mod_cast unite
    have cen : (4:ℚ)≤(2:ℚ)^k := by exact_mod_cast big
    rw [show max K ((1+p).factorization 2) = k from max_eq_right (by omega)]
    linarith [le_max_right ((2:ℚ)^K) (p-1:ℚ)]

theorem terminal_gains {a c K : ℕ} {S : Finset ℕ} (hK : 2≤K)
    (ha : 0<a) (hc : Odd c) (pr : ∀ p∈S,p.Prime ∧ ¬p∣2^a*c) (bal : Balanced a c S) :
    ∑ p∈terminal S, (2:ℚ)/max ((2:ℚ)^K) (p-1:ℚ) ≤ (2*c+4*(K+2):ℚ)*(1/2)^K := by
  classical
  let A := nonMersenne S
  let B := terminal S \ A
  have sub : A ⊆ terminal S := filter_subset _ _
  have le := nonMersenne_budget ha hc pr bal
  have powbound (d : ℕ) : d≤3^d := by
    induction d with
    | zero => simp
    | succ n ih => rw [pow_succ]; have := Nat.one_le_pow n 3 (by decide); omega
  have cardBound : A.card ≤ c := (powbound A.card).trans le
  let wgt := fun p : ℕ => (2:ℚ)/max ((2:ℚ)^K) (p-1:ℚ)
  have small : (∑ p∈A,wgt p) ≤ (2*c:ℚ)*(1/2)^K := by
    calc _ ≤ ∑ _p∈A, (2:ℚ)/(2:ℚ)^K := sum_le_sum fun p _ => by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity) (le_max_left _ _)
         _ = (A.card:ℚ) * (2/(2:ℚ)^K) := by simp
         _ ≤ _ := by rw [one_div,inv_pow]; have h : (A.card:ℚ) ≤ c := by exact_mod_cast cardBound
                     have pos : (0:ℚ) ≤ ((2:ℚ)^K)⁻¹ := by positivity
                     rw [div_eq_mul_inv]; nlinarith [mul_nonneg (sub_nonneg.mpr h) pos]
  let index := fun p : ℕ => (1+p).factorization 2
  have hm {p} (hp : p∈B) : ordCompl[2] (1+p)=1 := by
    by_contra ne
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,ne⟩)
  have inj : Set.InjOn index B := by
    intro p hp q hq eq
    have pval : 2^(index p) = 1+p := by simpa [index,hm hp] using Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
    have qval : 2^(index q) = 1+q := by simpa [index,hm hq] using Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
    rw [eq,qval] at pval
    omega
  have big : (∑ p∈B,wgt p) ≤ 4*((K+2:ℚ)*(1/2)^K) := by
    calc _ ≤ ∑ p∈B, 4*(1/2:ℚ)^max K (index p) := sum_le_sum fun p hp => mersenne_gain hK (hm hp)
         _ = 4 * ∑ k∈B.image index, (1/2:ℚ)^max K k := by rw [sum_image inj,mul_sum]
         _ ≤ _ := mul_le_mul_of_nonneg_left (sum_dyadic K _) (by norm_num)
  have h := add_le_add big small
  rw [show B = terminal S \ A from rfl, sum_sdiff sub] at h
  dsimp [wgt] at h
  linarith

end FixedTail

namespace FixedTail

open Finset Real

theorem reciprocal_tail {a c K : ℕ} {S : Finset ℕ} (hK : 2≤K) (ha : 0<a) (hc : Odd c)
    (oddS : ∀x∈S,Odd x) (pr : ∀ p∈S,p.Prime ∧ ¬p∣2^a*c) (bal : Balanced a c S) :
    ∑ p∈S.filter (fun p => 2^K<p), 1/(p+1:ℝ) ≤ (2*c+4*(K+2):ℝ)*(1/2)^K := by
  classical
  let T := 2^K
  let W := fun p : ℕ => (UnitaryForest.weight T p : ℝ)
  let G := fun p : ℕ => (2:ℝ)/max ((2:ℝ)^K) (p-1:ℝ)
  have wp {p : ℕ} (m : p∈S) : 0<W p := by
    have pp : (0:ℝ)<p := by exact_mod_cast (pr _ m).1.pos
    dsimp [W,UnitaryForest.weight]
    split_ifs <;> push_cast <;> positivity
  have gp (p : ℕ) : 0 ≤ G p := by
    dsimp [G]
    exact div_nonneg (by norm_num) ((show (0:ℝ)≤2^K by positivity).trans (le_max_left _ _))
  have bound : (∏p∈S,W p) ≤ ∏p∈terminal S,(1+G p) := by
    have b := terminal_tail (T:=T) (by dsimp [T];positivity) oddS pr bal
    have b' := Rat.cast_le (K:=ℝ) |>.mpr b
    push_cast at b'
    simpa [G,T,UnitaryForest.potential,W] using b'
  have fromlogs : (∑p∈S,Real.log (W p)) ≤ ∑p∈terminal S, Real.log (1+G p) := by
    rw [←Real.log_prod (fun p hp => (wp hp).ne'), ←Real.log_prod (fun p _ => (show 0<1+G p by linarith [gp p]).ne')]
    exact Real.log_le_log (prod_pos fun _ m => wp m) bound
  have use : (∑p∈S.filter (fun p => T<p),1/(p+1:ℝ)) ≤ ∑p∈S,Real.log (W p) := by
    rw [sum_filter]
    apply sum_le_sum
    intro p hp
    have pos : (0:ℝ)<p := by exact_mod_cast (pr _ hp).1.pos
    by_cases h : T<p
    · rw [if_pos h]
      have w : W p = (p+1:ℝ)/p := by simp [W,UnitaryForest.weight,h]
      have v := Real.one_sub_inv_le_log_of_pos (wp hp)
      rw [w] at v ⊢
      have eq : 1/(p+1:ℝ) = 1-((p+1:ℝ)/p)⁻¹ := by rw [inv_div]; field_simp; ring
      rw [eq]
      exact v
    · simp [h,W,UnitaryForest.weight]
  have logsmall : (∑p∈terminal S,Real.log (1+G p)) ≤ ∑p∈terminal S,G p := by
    apply sum_le_sum
    intro p hp
    simpa using Real.log_le_sub_one_of_pos (show 0<1+G p by linarith [gp p])
  have boundg := terminal_gains hK ha hc pr bal
  have rr := Rat.cast_le (K:=ℝ) |>.mpr boundg
  push_cast at rr
  exact use.trans (fromlogs.trans (logsmall.trans (by simpa [G] using rr)))

end FixedTail

namespace FixedDefect

open Finset FixedCore Borrowed.FixedCore

def den (c : ℕ) (T : Finset ℕ) : ℕ := 2*c*∏ p∈T,p

theorem contract_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (bounds : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∏ i∈s, f i ≤ ∑ i∈s, (1-f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have b := bounds i (mem_insert_self ..)
    have rest (j) (hj : j∈s) := bounds j (mem_insert_of_mem hj)
    have p : ∏ j∈s, f j ≤ 1 := prod_le_one (fun j m => (rest j m).1) (fun j m => (rest j m).2)
    rw [prod_insert hi,sum_insert hi]
    have nonneg := mul_nonneg (sub_nonneg.mpr b.2) (sub_nonneg.mpr p)
    linarith [ih rest]

theorem local_gap {a c : ℕ} {S T : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (bal : Balanced c a S) (pr : ∀ q∈S,q.Prime ∧ ¬q∣2^a*c) (sub : T ⊆ S) :
    1 / (den c T : ℚ) ≤ 1 / ((2:ℚ)^a+1) + ∑ q∈S\T, 1/(q+1:ℚ) := by
  classical
  let U := S\T
  let A := supply c T
  let B := den c T
  let X := 2^a
  let C := ∏ q∈U,q
  let D := ∏ q∈U, (1+q)
  have rel : (X+1)*A*D = X*B*C := by
    have split (f : ℕ → ℕ) : (∏q∈U,f q)*(∏q∈T,f q)=∏q∈S,f q := prod_sdiff sub
    unfold FixedCore.Balanced at bal
    rw [show sigma (2^a*c) = (2^a+1)*sigma c from sigma_power_two_times ha hc,
      ←split (fun q => 1+q),←split (fun q => q)] at bal
    dsimp only [X,A,B,C,D,den,supply]
    nlinarith only [bal]
  have cp : 0<C := prod_pos fun q h => (pr q (mem_sdiff.mp h).1).1.pos
  have dp : 0<D := prod_pos fun q _ => by omega
  have bp : 0<B := by
    have pos := prod_pos (fun q m => (pr q (sub m)).1.pos)
    dsimp only [B,den]
    positivity [hc.pos]
  have xp : 0<X := Nat.two_pow_pos a
  have gap : A+1 ≤ B := FixedCore.partial_ratio ha hc bal pr sub
  have bound : (1:ℚ)/B ≤ 1 - (A:ℚ)/B := by
    rw [le_sub_iff_add_le,←add_div,div_le_one (by exact_mod_cast bp)]
    exact_mod_cast (by omega : 1+A≤B)
  let f := fun q : ℕ => (q:ℚ)/(q+1:ℚ)
  have frac : (A:ℚ)/B = ((X:ℚ)/(X+1:ℚ)) * ∏q∈U,f q := by
    simp only [f,prod_div_distrib]
    have cval : (C:ℚ) = ∏q∈U,(q:ℚ) := by simp [C]
    have dval : (D:ℚ) = ∏q∈U,(q+1:ℚ) := by simp [D,add_comm]
    rw [←cval,←dval]
    have bpos : (0:ℚ)<B := by exact_mod_cast bp
    have dpos : (0:ℚ)<D := by exact_mod_cast dp
    have xpos : (0:ℚ)<X := by exact_mod_cast xp
    field_simp
    exact_mod_cast (by nlinarith only [rel] : A*(X+1)*D=B*X*C)
  have one (q : ℕ) : 0 ≤ f q ∧ f q ≤ 1 :=
    ⟨by dsimp [f];positivity,by dsimp [f];rw [div_le_one (by positivity)];linarith⟩
  have prod := contract_prod U f (fun q _ => one q)
  have ux : ∏q∈U,f q ≤ 1 := prod_le_one (fun q _ => (one q).1) (fun q _ => (one q).2)
  have xpos : (0:ℚ)<X := by exact_mod_cast xp
  have xx : 1-((X:ℚ)/(X+1:ℚ)) = 1/(X+1:ℚ) := by field_simp;ring
  have id (q : ℕ) : 1-f q = 1/(q+1:ℚ) := by dsimp [f];field_simp;ring
  have nonneg := mul_nonneg (show 0≤1-((X:ℚ)/(X+1:ℚ)) by rw [xx];positivity) (sub_nonneg.mpr ux)
  rw [frac] at bound
  simp_rw [id] at prod
  have castX : (X:ℚ)=(2:ℚ)^a := by simp [X]
  rw [←castX]
  change 1/(B:ℚ) ≤ 1/((X:ℚ)+1) + ∑q∈U,1/(q+1:ℚ)
  linarith

end FixedDefect

namespace FixedTail

open Finset Filter Topology FixedDefect

theorem extension_rate (c : ℕ) :
    Tendsto (fun K : ℕ => (1 + 2*c + 4*(K+2):ℝ)*(1/2)^K) atTop (𝓝 0) := by
  have r : Tendsto (fun K : ℕ => (1/2:ℝ)^K) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have kr := tendsto_self_mul_const_pow_of_lt_one (r:= (1/2:ℝ)) (by norm_num) (by norm_num)
  let b : ℝ := 1+2*c+8
  have a := (tendsto_const_nhds (x:=b)).mul r
  have z := a.add ((tendsto_const_nhds (x:=(4:ℝ))).mul kr)
  convert z using 1
  · funext K; dsimp [b];ring
  · simp

theorem bounded_extension (c : ℕ) (T : Finset ℕ) (hc : Odd c) (tp : ∀p∈T,0<p) :
    ∃ K : ℕ, 2≤K ∧ ∀ {a : ℕ} {S : Finset ℕ}, K≤a →
      (∀p∈S,p.Prime ∧ ¬p∣2^a*c) → Balanced a c S → T⊆S →
      ∃ q∈S\T, q≤2^K := by
  classical
  have bp : 0 < den c T := by
    have tpos := prod_pos tp
    dsimp only [den]
    positivity [hc.pos]
  have bpr : (0:ℝ)<den c T := by exact_mod_cast bp
  have ev := (extension_rate c).eventually_lt_const (show 0 < (1:ℝ)/(den c T) by positivity)
  obtain ⟨M,hM⟩ := eventually_atTop.1 ev
  let K := max M 2
  have hK := le_max_right M 2
  have stop := hM K (le_max_left M 2)
  refine ⟨K,hK,?_⟩
  intro a S ka pr bal sub
  have ha : 0<a := by dsimp [K] at ka;omega
  by_contra! excluded
  have oddS (p) (m : p∈S) : Odd p := by
    apply (pr p m).1.odd_of_ne_two
    rintro rfl
    exact (pr _ m).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
  have small : S\T ⊆ S.filter (fun p=>2^K<p) := fun q hq =>
    mem_filter.mpr ⟨(mem_sdiff.mp hq).1,excluded q hq⟩
  have up := (sum_le_sum_of_subset_of_nonneg small (fun q _ _ => (by positivity : (0:ℝ)≤1/(q+1:ℝ)))).trans
    (reciprocal_tail hK ha hc oddS pr bal)
  have raw := FixedDefect.local_gap ha hc bal pr sub
  have lower := Rat.cast_le (K:=ℝ) |>.mpr raw
  push_cast at lower
  have mono : (2:ℝ)^K ≤ 2^a := pow_le_pow_right₀ (by norm_num) ka
  have coeff : (1:ℝ)/((2:ℝ)^a+1) ≤ (1/2:ℝ)^K := by
    calc
      _ ≤ 1/(2:ℝ)^K := one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = _ := by rw [one_div_pow]
  linarith

end FixedTail

namespace FixedTail

open Finset Filter

theorem infinite_limit_support {c : ℕ} (hc : Odd c)
    (a : ℕ → ℕ) (S : ℕ → Finset ℕ) (ha : Tendsto a atTop atTop)
    (pr : ∀ i p, p∈S i → p.Prime ∧ ¬p∣2^(a i)*c)
    (bal : ∀i, Balanced (a i) c (S i)) (L : Set ℕ)
    (stable : ∀p, ∀ᶠ i in atTop, p∈S i ↔ p∈L) : L.Infinite := by
  classical
  intro hf
  let T := hf.toFinset
  have mT (p : ℕ) : p∈T ↔ p∈L := hf.mem_toFinset
  have tp : ∀p∈T,0<p := by
    intro p hp
    obtain ⟨i,hi⟩ := (stable p).exists
    exact (pr i p (hi.mpr ((mT p).mp hp))).1.pos
  obtain ⟨K,hK,ext⟩ := bounded_extension c T hc tp
  let W := T ∪ range (2^K+1)
  have mems : ∀ᶠ i in atTop, ∀p∈W, p∈S i ↔ p∈L :=
    (Filter.eventually_all_finset W).mpr (fun p _ => stable p)
  obtain ⟨i,li,mi⟩ := ((ha.eventually_ge_atTop K).and mems).exists
  have sub : T⊆S i := fun p hp =>
    (mi p (mem_union_left _ hp)).mpr ((mT p).mp hp)
  obtain ⟨q,hq,bq⟩ := ext li (pr i) (bal i) sub
  have wq : q∈W := mem_union_right _ (mem_range.mpr (by omega))
  exact (mem_sdiff.mp hq).2 ((mT q).mpr ((mi q wq).mp (mem_sdiff.mp hq).1))

end FixedTail

namespace FixedTail

open Finset Filter Topology Real

noncomputable def factor (p : ℕ) : ℝ := (1+p:ℝ)/p

noncomputable def target (c : ℕ) : ℝ := (2*c:ℝ)/FixedCore.sigma c

noncomputable def supportPrefix (L : Set ℕ) (K : ℕ) : Finset ℕ :=
  by classical exact (range (2^K+1)).filter (·∈L)

theorem factor_pos {p : ℕ} (hp : 0<p) : 0<factor p := by
  dsimp [factor]; positivity

theorem target_pos {c : ℕ} (hc : Odd c) : 0<target c := by
  unfold target
  positivity [hc.pos,FixedCore.sigma_pos c]

theorem balanced_identity {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*c) (bal : Balanced a c S) :
    target c = (1+1/(2:ℝ)^a)*(∏p∈S,factor p) := by
  classical
  change FixedCore.Balanced c a S at bal
  unfold FixedCore.Balanced at bal
  rw [show FixedCore.sigma (2^a*c) = (2^a+1)*FixedCore.sigma c from
    Borrowed.FixedCore.sigma_power_two_times ha hc] at bal
  have pos : 0<∏p∈S,p := prod_pos fun p hp => (pr p hp).1.pos
  have b : (0:ℝ)<∏p∈S,(p:ℝ) := prod_pos fun p hp => by exact_mod_cast (pr p hp).1.pos
  have sg : (0:ℝ)<FixedCore.sigma c := by exact_mod_cast FixedCore.sigma_pos c
  have h : (((2:ℝ)^a+1)*FixedCore.sigma c)*(∏p∈S,(1+p:ℝ)) =
      2*(2^a*(c:ℝ))*(∏p∈S,(p:ℝ)) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) bal
    push_cast at h
    exact h
  simp only [target,factor,prod_div_distrib]
  field_simp
  nlinarith only [h]

theorem log_at_cutoff {a c K : ℕ} {S : Finset ℕ} (hK : 2≤K) (ka : K≤a)
    (hc : Odd c) (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*c) (bal : Balanced a c S) :
    let cut := S.filter (·≤2^K)
    0 ≤ log (target c) - ∑p∈cut,log (factor p) ∧
    log (target c) - ∑p∈cut,log (factor p) ≤
      2*((1+2*c+4*(K+2):ℝ)*(1/2)^K) := by
  classical
  have ha : 0<a := by omega
  have oddS (p) (m : p∈S) : Odd p := by
    apply (pr p m).1.odd_of_ne_two
    rintro rfl
    exact (pr _ m).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
  let U := S.filter (fun p => 2^K<p)
  let T := S.filter (·≤2^K)
  change 0 ≤ log (target c) - ∑p∈T,log (factor p) ∧ _
  have split : (∑p∈T,log (factor p)) + (∑p∈U,log (factor p)) = ∑p∈S,log (factor p) := by
    simpa only [T,U,not_le] using sum_filter_add_sum_filter_not S (·≤2^K) (fun p=>log (factor p))
  have fge (p) (m : p∈S) : (1:ℝ)≤factor p := by
    have h : (0:ℝ)<p := by exact_mod_cast (pr p m).1.pos
    rw [factor,le_div_iff₀ h];linarith
  have bpos : (0:ℝ)<1+1/(2:ℝ)^a := by positivity
  have ppos : 0 < ∏p∈S,factor p := prod_pos (fun p m=>factor_pos (pr p m).1.pos)
  have rel := congrArg log (balanced_identity ha hc pr bal)
  rw [log_mul bpos.ne' ppos.ne',log_prod (fun p m=>(factor_pos (pr p m).1.pos).ne'),←split] at rel
  have n : 0 ≤ ∑p∈U,log (factor p) := sum_nonneg (fun p m=>log_nonneg (fge p (mem_filter.mp m).1))
  have nb : 0≤log (1+1/(2:ℝ)^a) := log_nonneg (by linarith [show (0:ℝ)≤1/(2:ℝ)^a by positivity])
  have cs : log (1+1/(2:ℝ)^a) ≤ (1/2:ℝ)^K := by
    have mono : (2:ℝ)^K ≤ 2^a := pow_le_pow_right₀ (by norm_num) ka
    calc
      _ ≤ 1/(2:ℝ)^a := by simpa using log_le_sub_one_of_pos bpos
      _ ≤ 1/(2:ℝ)^K := one_div_le_one_div_of_le (by positivity) mono
      _ = _ := by rw [one_div_pow]
  have us : (∑p∈U,log (factor p)) ≤ 2*(∑p∈U,1/(p+1:ℝ)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro p m
    have pp := (pr p (mem_filter.mp m).1).1
    have h : (0:ℝ)<p := by exact_mod_cast pp.pos
    have ge : (1:ℝ)≤p := by exact_mod_cast pp.one_le
    calc
      _ ≤ factor p - 1 := log_le_sub_one_of_pos (factor_pos pp.pos)
      _ ≤ _ := by
        dsimp [factor]; field_simp; nlinarith
  have b := reciprocal_tail hK ha hc oddS pr bal
  change (∑p∈U,1/(p+1:ℝ)) ≤ _ at b
  constructor
  · linarith
  · change log (target c) - ∑p∈T,log (factor p) ≤ _
    have powpos : 0≤(1/2:ℝ)^K := by positivity
    linarith

end FixedTail

namespace FixedTail

open Finset Filter Topology Real

theorem limiting_euler_product {c : ℕ} (hc : Odd c) (a : ℕ → ℕ)
    (S : ℕ → Finset ℕ) (ha : Tendsto a atTop atTop)
    (pr : ∀i p,p∈S i → p.Prime ∧ ¬p∣2^(a i)*c)
    (bal : ∀i,Balanced (a i) c (S i)) (L : Set ℕ)
    (stable : ∀p, ∀ᶠ i in atTop, p∈S i ↔ p∈L) :
    Tendsto (fun K => ∏ p ∈ supportPrefix L K, factor p) atTop (𝓝 (target c)) := by
  classical
  let gap := fun K : ℕ => log (target c) - ∑p∈supportPrefix L K, log (factor p)
  have est (K : ℕ) (hK : 2≤K) : 0≤gap K ∧ gap K ≤ 2*((1+2*c+4*(K+2):ℝ)*(1/2)^K) := by
    let W := range (2^K+1)
    have mems : ∀ᶠ i in atTop, ∀ p∈W, p∈S i ↔ p∈L :=
      (eventually_all_finset W).mpr (fun p _=>stable p)
    obtain ⟨i,li,mi⟩ := ((ha.eventually_ge_atTop K).and mems).exists
    have eq : (S i).filter (·≤2^K) = supportPrefix L K := by
      ext p
      simp only [supportPrefix,mem_filter,mem_range,Nat.lt_succ_iff]
      by_cases h : p≤2^K
      · rw [mi p (mem_range.mpr (by omega : p<2^K+1))]
        tauto
      · simp [h]
    simpa [gap,←eq] using log_at_cutoff hK li hc (pr i) (bal i)
  have rate := (tendsto_const_nhds (x:=(2:ℝ))).mul (extension_rate c)
  have zero : Tendsto gap atTop (𝓝 0) := squeeze_zero'
    ((eventually_ge_atTop 2).mono fun K h => (est K h).1)
    ((eventually_ge_atTop 2).mono fun K h => (est K h).2) (by simpa using rate)
  have logs : Tendsto (fun K => ∑p∈supportPrefix L K,log (factor p)) atTop (𝓝 (log (target c))) := by
    simpa [gap,sub_sub_cancel] using (tendsto_const_nhds (x:=log (target c))).sub zero
  have pos (p : ℕ) (hp : p∈L) : 0<factor p := by
    obtain ⟨i,hi⟩ := (stable p).exists
    exact factor_pos (pr i p (hi.mpr hp)).1.pos
  have logeq (K : ℕ) : rexp (∑p∈supportPrefix L K, log (factor p)) = ∏p∈supportPrefix L K,factor p := by
    have e (p : ℕ) (hp : p∈supportPrefix L K) := pos p (mem_filter.mp hp).2
    rw [←log_prod (fun p h=>(e p h).ne'),exp_log (prod_pos e)]
  simpa [Function.comp_def,logeq,exp_log (target_pos hc)] using (Real.continuous_exp.tendsto _).comp logs

end FixedTail

namespace FixedTail

open Finset Filter Topology

theorem support_subsequence (S : ℕ → Finset ℕ) :
    ∃ (φ : ℕ → ℕ) (L : Set ℕ), StrictMono φ ∧
      ∀ p, ∀ᶠ i in atTop, p∈S (φ i) ↔ p∈L := by
  classical
  let ch : ℕ → ℕ → Fin 2 := fun i p => if p∈S i then 1 else 0
  obtain ⟨b,φ,sm,cv⟩ := CompactSpace.tendsto_subseq ch
  refine ⟨φ,{p | b p=1},sm,?_⟩
  intro p
  have lim := tendsto_pi_nhds.mp cv p
  have eventual : ∀ᶠ i in atTop, ch (φ i) p = b p :=
    lim ((mem_nhds_discrete).2 (show b p ∈ ({b p}:Set (Fin 2)) by simp))
  filter_upwards [eventual] with i h
  rw [←h]
  simp [ch]

theorem exists_limiting_support {c : ℕ} (hc : Odd c) (a : ℕ → ℕ)
    (S : ℕ → Finset ℕ) (ha : Tendsto a atTop atTop)
    (pr : ∀i p,p∈S i → p.Prime ∧ ¬p∣2^(a i)*c)
    (bal : ∀i,Balanced (a i) c (S i)) :
    ∃ (φ : ℕ → ℕ) (L : Set ℕ), StrictMono φ ∧ L.Infinite ∧
      (∀ p, ∀ᶠ i in atTop, p∈S (φ i) ↔ p∈L) ∧
      Tendsto (fun K => ∏p∈supportPrefix L K,factor p) atTop (𝓝 (target c)) := by
  obtain ⟨φ,L,sm,stable⟩ := support_subsequence S
  have diverges := ha.comp sm.tendsto_atTop
  refine ⟨φ,L,sm,?_,stable,?_⟩
  · exact infinite_limit_support hc (a∘φ) (S∘φ) diverges (fun i=>pr (φ i)) (fun i=>bal (φ i)) L stable
  · exact limiting_euler_product hc (a∘φ) (S∘φ) diverges (fun i=>pr (φ i)) (fun i=>bal (φ i)) L stable

end FixedTail

noncomputable section

namespace ClassSeven

open Finset Filter Topology

def exceptionalFinset (S : Finset ℕ) : Finset ℕ := by
  classical exact S.filter fun s => ¬ ∃ q∈S, s+1=2*q

def exceptionalSet (L : Set ℕ) : Set ℕ := {s | s∈L ∧ ¬∃ q∈L, s+1=2*q}

theorem exception_stability {S : ℕ → Finset ℕ} {L : Set ℕ}
    (stable : ∀ p, ∀ᶠ i in atTop, p∈S i ↔ p∈L) (s : ℕ) :
    ∀ᶠ i in atTop, s∈exceptionalFinset (S i) ↔ s∈exceptionalSet L := by
  classical
  filter_upwards [stable s,stable ((s+1)/2)] with i hi link
  simp only [exceptionalFinset,exceptionalSet,Finset.mem_filter,Set.mem_ofPred_eq,hi]
  have leaf : (∃ q∈S i,s+1=2*q) ↔ ∃ q∈L,s+1=2*q := by
    constructor
    · rintro ⟨q,hq,e⟩
      have h : (s+1)/2 = q := by omega
      exact ⟨q,(h ▸ link).mp hq,e⟩
    · rintro ⟨q,hq,e⟩
      have h : (s+1)/2 = q := by omega
      exact ⟨q,(h ▸ link).mpr hq,e⟩
  simp only [leaf]

theorem limit_exception_bound {S : ℕ → Finset ℕ} {L : Set ℕ} {H : ℕ}
    (stable : ∀ p, ∀ᶠ i in atTop, p∈S i ↔ p∈L)
    (cap : ∀ i, (exceptionalFinset (S i)).card ≤ H) :
    (exceptionalSet L).Finite ∧ (exceptionalSet L).ncard ≤ H := by
  classical
  have test (W : Finset ℕ) (sub : ↑W ⊆ exceptionalSet L) : W.card≤H := by
    have all := (eventually_all_finset W).mpr (fun p _ => exception_stability stable p)
    obtain ⟨i,h⟩ := all.exists
    apply (Finset.card_le_card (t:=exceptionalFinset (S i)) ?_).trans (cap i)
    exact fun p hp => (h p hp).mpr (sub hp)
  have fin : (exceptionalSet L).Finite := by
    by_contra inf
    obtain ⟨W,sub,c⟩ := Set.Infinite.exists_subset_card_eq inf (H+1)
    have := test W sub
    omega
  refine ⟨fin,?_⟩
  rw [Set.ncard_eq_toFinset_card _ fin]
  exact test fin.toFinset (by simp)

end ClassSeven

end

namespace PrimeRay

theorem no_repeated_window (x k : ℕ → ℕ) (L : ℕ) (hL : 0 < L)
    (hp : (x 0).Prime) (oddp : 2 < x 0)
    (step : ∀ n < x 0 * L, x (n+1)+1 = 2^(k n) * x n)
    (repeatBlock : ∀ n < x 0 * L, k n = k (n%L))
    (primes : ∀ n ≤ x 0*L, (x n).Prime)
    (grow : ∀ n ≤ x 0*L, 0<n → x 0 < x n) : False := by
  let p := x 0
  let _ : Fact p.Prime := ⟨hp⟩
  have two : (2 : ZMod p) ≠ 0 := by
    intro hz
    have d := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    exact (Nat.not_le_of_gt oddp) (Nat.le_of_dvd (by decide) d)
  let sample (i : Fin (p+1)) : ZMod p := x (i.val * L)
  have collision : ¬ Function.Injective sample := by
    intro inj
    have bound := Fintype.card_le_of_injective sample inj
    simp at bound
  obtain ⟨i,j,same,ne⟩ := Function.not_injective_iff.mp collision
  have back (a b : ℕ) (ab : a < b) (bp : b ≤ p)
      (eq : (x (a*L) : ZMod p) = x (b*L)) : False := by
    let d := (b-a)*L
    have end_eq : a*L+d=b*L := by dsimp [d]; rw [←Nat.add_mul,show a+(b-a)=b by omega]
    have domain : b*L≤p*L := Nat.mul_le_mul_right L bp
    have pull (n : ℕ) (hn : n ≤ a*L) (hn' : (x n : ZMod p) = x (n+d)) :
        (x 0 : ZMod p) = x d := by
      induction n with
      | zero => simpa using hn'
      | succ n ih =>
        have hn1 : n<p*L := by omega
        have hn2 : n+d<p*L := by omega
        have exp : k n = k (n+d) := by
          rw [repeatBlock n hn1,repeatBlock (n+d) hn2]
          simp [d,Nat.add_mul_mod_self_right]
        have left : (x (n+1) : ZMod p)+1 = (2:ZMod p)^(k n) * x n := by
          simpa using congrArg (fun m : ℕ => (m : ZMod p)) (step n hn1)
        have right : (x (n+d+1) : ZMod p)+1 = (2:ZMod p)^(k (n+d)) * x (n+d) := by
          simpa using congrArg (fun m : ℕ => (m : ZMod p)) (step (n+d) hn2)
        have old : (x (n+1) : ZMod p) = x (n+d+1) := by
          rwa [show n+d+1=n+1+d by omega]
        rw [←exp,←old, left] at right
        exact ih (by omega) (mul_left_cancel₀ (pow_ne_zero _ two) right)
    have atEnd : (x (a*L) : ZMod p) = x (a*L+d) := by rwa [end_eq]
    have first := pull (a*L) le_rfl atEnd
    have zero : (x d : ZMod p)=0 := by rw [←first]; exact (ZMod.natCast_eq_zero_iff (x 0) p).2 dvd_rfl
    have divides := (ZMod.natCast_eq_zero_iff _ _).1 zero
    have dd : d ≤ x 0 * L := by change d≤p*L; omega
    have dp : 0<d := Nat.mul_pos (by omega) hL
    exact (Nat.ne_of_lt (grow d dd dp)) ((Nat.prime_dvd_prime_iff_eq hp (primes d dd)).1 divides)
  rcases lt_or_gt_of_ne ne with ij|ji
  · exact back i j ij (by omega) same
  · exact back j i ji (by omega) same.symm

theorem chain_grows (x k : ℕ → ℕ) (start : ∀ n, 1 < x n) (positive : ∀ n, 0 < k n)
    (step : ∀ n, x (n+1)+1 = 2^(k n)*x n) : StrictMono x := by
  apply strictMono_nat_of_lt_succ
  intro n
  have t : 2 ≤ 2^(k n) := by
    calc
      2 = 2^(1:ℕ) := by norm_num
      _ ≤ 2^(k n) := Nat.pow_le_pow_right (by decide) (positive n)
  have h := Nat.mul_le_mul_right (x n) t
  have := step n
  have := start n
  omega

end PrimeRay

namespace ClassSeven

def binaryValue (p i : ℕ) : ℕ := (p-1)*2^i+1

theorem binary_start {p : ℕ} (hp : 0<p) : binaryValue p 0 = p := by
  simp [binaryValue,Nat.sub_add_cancel hp]

theorem binary_succ (p i : ℕ) : binaryValue p (i+1)+1=2*binaryValue p i := by
  simp only [binaryValue,pow_succ]
  ring

theorem prime_length {p n : ℕ} (podd : 2<p) (prime : ∀ i≤n, (binaryValue p i).Prime) : n<p := by
  by_contra! pn
  have first := binary_start (by omega : 0<p)
  have gt (i : ℕ) : 1<binaryValue p i := by
    have one : 1 ≤ 2^i := Nat.one_le_pow _ _ (by decide)
    have h := Nat.mul_le_mul_left (p-1) one
    dsimp [binaryValue]
    omega
  have steps (i : ℕ) : binaryValue p (i+1)+1=2^1*binaryValue p i := by simpa using binary_succ p i
  have mono := PrimeRay.chain_grows (binaryValue p) (fun _ => 1) gt (fun _ => by decide) steps
  apply PrimeRay.no_repeated_window (binaryValue p) (fun _ => 1) 1 (by decide)
       (prime 0 (Nat.zero_le _)) (by simpa [first] using podd) (fun i _ => steps i)
       (fun _ _ => rfl)
  · intro i hi
    apply prime i
    simpa [first] using hi.trans (by simpa [first] using pn : binaryValue p 0 * 1 ≤ n)
  · intro i _ ip; exact mono ip

theorem finite_of_finitely_many_exceptions {L : Set ℕ}
    (primes : ∀ s∈L, s.Prime ∧ 2<s)
    (bad : {s | s∈L ∧ ¬∃ q∈L, s+1=2*q}.Finite) : L.Finite := by
  classical
  obtain ⟨M,cut⟩ := bad.bddAbove
  have reach (s : ℕ) : s∈L → ∃ p∈L, p≤M ∧ ∃ n, s=binaryValue p n ∧
      ∀ i≤n, (binaryValue p i).Prime := by
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro hs
      have ps := primes s hs
      by_cases isBad : ¬∃ q∈L, s+1=2*q
      · refine ⟨s,hs,cut ⟨hs,isBad⟩,0,(binary_start (by omega)).symm,?_⟩
        intro i hi
        obtain rfl := Nat.eq_zero_of_le_zero hi
        simpa only [binary_start ps.1.pos] using ps.1
      · obtain ⟨q,hq,link⟩ := not_not.mp isBad
        have pq := primes q hq
        obtain ⟨p,hp,pm,n,qn,pchain⟩ := ih q (by omega) hq
        have sn : s=binaryValue p (n+1) := by
          have := binary_succ p n
          omega
        refine ⟨p,hp,pm,n+1,sn,?_⟩
        intro i hi
        rcases Nat.lt_or_eq_of_le hi with lt|rfl
        · exact pchain i (by omega)
        · rw [←sn]; exact ps.1
  apply (Set.finite_Iic (M*2^M+1)).subset
  intro s hs
  obtain ⟨p,hp,pm,n,rfl,chain⟩ := reach s hs
  have lo := prime_length (primes p hp).2 chain
  exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))) 1

end ClassSeven

namespace ClassSeven

open Filter Topology

theorem prefix_agreement {S : ℕ → Finset ℕ} {R : ℕ → ℕ}
    (grow : Tendsto R atTop atTop) (p : ℕ) :
    ∀ᶠ i in atTop, p ∈ (S i).filter (· ≤ R i) ↔ p ∈ S i := by
  filter_upwards [grow.eventually_ge_atTop p] with i hi
  simp [hi]

theorem prefix_stability {S : ℕ → Finset ℕ} {R : ℕ → ℕ} {L : Set ℕ}
    (grow : Tendsto R atTop atTop) (stable : ∀ p, ∀ᶠ i in atTop, p∈S i ↔ p∈L) :
    ∀ p, ∀ᶠ i in atTop, p ∈ (S i).filter (· ≤ R i) ↔ p ∈ L := by
  intro p
  filter_upwards [prefix_agreement (S:=S) grow p,stable p] with i truncated full
  exact truncated.trans full

theorem no_unbounded_growing_prefix {c H : ℕ} (hc : Odd c) (a R : ℕ → ℕ)
    (S : ℕ → Finset ℕ) (ha : Tendsto a atTop atTop) (grow : Tendsto R atTop atTop)
    (pr : ∀ i p, p∈S i → p.Prime ∧ ¬p∣2^(a i)*c)
    (bal : ∀ i, FixedTail.Balanced (a i) c (S i))
    (cap : ∀ i, (exceptionalFinset ((S i).filter (· ≤ R i))).card ≤ H) : False := by
  obtain ⟨φ,L,sm,inf,stable,_⟩ := FixedTail.exists_limiting_support hc a S ha pr bal
  have st : ∀ p, ∀ᶠ i in atTop, p ∈ (S (φ i)).filter (· ≤ R (φ i)) ↔ p ∈ L :=
    prefix_stability (S:=S ∘ φ) (R:=R ∘ φ) (grow.comp sm.tendsto_atTop) stable
  have bad := (limit_exception_bound st (fun i => cap (φ i))).1
  apply inf <| finite_of_finitely_many_exceptions ?_ bad
  intro p hp
  have exp : ∀ᶠ i in atTop, 1 ≤ a (φ i) := (ha.comp sm.tendsto_atTop).eventually_ge_atTop 1
  obtain ⟨i,h,hi⟩ := ((stable p).and exp).exists
  have info := pr (φ i) p (h.mpr hp)
  have twoD : 2 ∣ 2^(a (φ i))*c := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  have ne : p ≠ 2 := fun e => info.2 (e ▸ twoD)
  exact ⟨info.1,by have := info.1.two_le; omega⟩

theorem no_unbounded_prefix {c H : ℕ} (hc : Odd c) (a : ℕ → ℕ) (S : ℕ → Finset ℕ)
    (ha : Tendsto a atTop atTop)
    (pr : ∀ i p, p∈S i → p.Prime ∧ ¬p∣2^(a i)*c)
    (bal : ∀ i, FixedTail.Balanced (a i) c (S i))
    (cap : ∀ i, (exceptionalFinset ((S i).filter (· ≤ i))).card ≤ H) : False :=
  no_unbounded_growing_prefix hc a id S ha tendsto_id pr bal cap

theorem uniform_exception_prefix {c : ℕ} (hc : Odd c) (H : ℕ) :
    ∃ N : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, N ≤ a →
      (∀ p∈S,p.Prime ∧ ¬p∣2^a*c) → FixedTail.Balanced a c S →
      H < (exceptionalFinset (S.filter (· ≤ N))).card := by
  classical
  by_contra! fail
  choose a S large pr bal cap using fail
  have escape : Tendsto a atTop atTop := tendsto_atTop_mono large tendsto_id
  exact no_unbounded_prefix hc a S escape pr bal cap

end ClassSeven

namespace TerminalBudget

open Finset FixedCore ArithmeticFunction

theorem pure_is_three_or_seven {s : ℕ} (prime : s.Prime) (pure : oddpart s=1) :
    s=3 ∨ s%24=7 := by
  have p := prime_cost prime pure
  have value := shift_cost pure
  by_cases two : cost s=2
  · left; rw [two] at value; omega
  right
  have odd := p.odd_of_ne_two two
  have three : 3 ∣ 2^(cost s)+1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
  have eight : 8 ∣ 2^(cost s) := pow_dvd_pow 2 (show 3≤cost s by have := p.two_le; omega)
  omega

end TerminalBudget

namespace TerminalBudget

open Finset FixedCore ArithmeticFunction

theorem prefix_seven_terminals {a c h : ℕ} {S D F : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (bal : Balanced c a S) (pr : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c)
    (subD : D⊆S) (closed : ∀ s∈D, ∀ q∈S, q∣1+s → q∈D)
    (h7 : (D.filter (fun s => s%24=7)).card ≤ h) (sub : F⊆D)
    (term : ∀ s ∈ F, Terminal D s) : F.card ≤ cardFactors c + h + 1 := by
  let U := F.filter (fun s => oddpart s = 1)
  let V := F.filter (fun s => ¬oddpart s = 1)
  have vs : V⊆F := filter_subset ..
  have vc := impure_le_core_multiplicity ha hc bal pr ((vs.trans sub).trans subD)
    (fun s hs q hq dq => term s (vs hs) q (closed s (sub (vs hs)) q hq dq) dq) (fun _ hs => (mem_filter.mp hs).2)
  have put : U ⊆ insert 3 (D.filter (fun s => s%24=7)) := by
    intro s hs
    have hsD := sub (mem_filter.mp hs).1
    rcases pure_is_three_or_seven (pr s (subD hsD)).1 (mem_filter.mp hs).2 with rfl|seven
    · exact mem_insert_self ..
    · exact mem_insert_of_mem (mem_filter.mpr ⟨hsD,seven⟩)
  have uc := (card_le_card put).trans (card_insert_le ..)
  have sum : U.card+V.card=F.card := Finset.card_filter_add_card_filter_not ..
  omega

theorem prefix_seven_forks {a c h : ℕ} {S D B : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (bal : Balanced c a S) (pr : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c)
    (subD : D⊆S) (closed : ∀ s∈D, ∀ q∈S, q∣1+s → q∈D)
    (h7 : (D.filter (fun s => s%24=7)).card ≤ h) (sub : B⊆D)
    (fork : ∀ s ∈ B, ∃ u ∈ D, ∃ v ∈ D, u≠v ∧ u∣1+s ∧ v∣1+s) :
    B.card ≤ cardFactors c + h + 1 := by
  classical
  let C := fun s => D.filter (fun q => q∣1+s)
  let T := D.filter (fun s => (C s).card=0)
  have ts : T ⊆ D := filter_subset ..
  have terminal : ∀ s ∈ T, Terminal D s := by
    intro s hs q hq d
    have empty := Finset.card_eq_zero.mp (mem_filter.mp hs).2
    have mem : q ∈ C s := mem_filter.mpr ⟨hq,d⟩
    rw [empty] at mem; exact notMem_empty _ mem
  have top := prefix_seven_terminals ha hc bal pr subD closed h7 ts terminal
  have disj : (D : Set ℕ).PairwiseDisjoint C := by
    intro u hu v hv ne
    apply Finset.disjoint_left.mpr
    intro z zu zv
    obtain ⟨zs,du⟩ := mem_filter.mp zu
    obtain ⟨_,dv⟩ := mem_filter.mp zv
    have z2 : z≠2 := by
      rintro rfl
      exact (pr 2 (subD zs)).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
    exact ne ((LaterFork.onlySource_of_edge pr bal (subD hu) ⟨subD zs,du⟩ z2).2.2.2 v (subD hv) dv).symm
  have ec : ∑ x ∈ D, (C x).card ≤ D.card := by
    rw [←card_biUnion disj]
    apply card_le_card
    intro y hy
    obtain ⟨x,_,xy⟩ := mem_biUnion.mp hy
    exact (mem_filter.mp xy).1
  have row (s : ℕ) (hs : s∈D) :
      (if s∈B then 1 else 0) + 1 ≤ (C s).card + (if s∈T then 1 else 0) := by
    by_cases b : s∈B
    · obtain ⟨u,hu,v,hv,ne,du,dv⟩ := fork s b
      have pair : 1 < (C s).card := Finset.one_lt_card.mpr
        ⟨u,mem_filter.mpr ⟨hu,du⟩,v,mem_filter.mpr ⟨hv,dv⟩,ne⟩
      simp only [if_pos b]; omega
    · by_cases t : s∈T
      · simp [b,t]
      · have nz : (C s).card≠0 := fun e => t (mem_filter.mpr ⟨hs,e⟩)
        simp only [if_neg b, if_neg t, zero_add, add_zero]; exact Nat.pos_of_ne_zero nz
  have total := Finset.sum_le_sum row
  have indicator (A : Finset ℕ) (aS : A⊆D) :
      ∑ x ∈ D, (if x∈A then 1 else 0) = A.card := by
    rw [←Finset.sum_filter]
    have eq : D.filter (fun x => x∈A)=A := by ext x; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => aS h)
    simp [eq]
  simp only [sum_add_distrib,indicator B sub,indicator T ts,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at total
  omega

end TerminalBudget

namespace ClassSeven

theorem closed_size_prefix {a c K : ℕ} {S : Finset ℕ} (ha : 0<a)
    (pr : ∀ p∈S,p.Prime ∧ ¬p∣2^a*c) :
    ∀ s∈S.filter (·≤K), ∀ q∈S, q∣1+s → q∈S.filter (·≤K) := by
  intro s hs q hq dq
  obtain ⟨sm,sk⟩ := Finset.mem_filter.mp hs
  have oddAt (p) (hm : p∈S) : Odd p := by
    apply (pr p hm).1.odd_of_ne_two
    rintro rfl
    exact (pr 2 hm).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
  have gt : 2<q := by
    have := (pr q hq).1.odd_iff.mp (oddAt q hq)
    omega
  have lt := Borrowed.PrimeShift.odd_child_lt gt (oddAt q hq) (oddAt s sm) dq
  exact Finset.mem_filter.mpr ⟨hq,lt.le.trans sk⟩

end ClassSeven

namespace ClassSeven

open Finset FixedCore

theorem prefix_exception_bound {c a h : ℕ} {S D : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (bal : Balanced c a S) (pr : ∀ p∈S,p.Prime ∧ ¬p∣2^a*c)
    (sub : D ⊆ S) (closed : ∀ s∈D, ∀ q∈S, q∣1+s → q∈D)
    (h7 : (D.filter (fun s => s%24=7)).card≤h) :
    (exceptionalFinset D).card ≤ exceptionBudget c h := by
  apply cover_prefix_exceptions ha hc bal pr sub closed h7
  · exact fun _ => TerminalBudget.prefix_seven_terminals ha hc bal pr sub closed h7
  · exact fun _ => TerminalBudget.prefix_seven_forks ha hc bal pr sub closed h7

theorem uniform_seven_prefix {c : ℕ} (hc : Odd c) (h : ℕ) :
    ∃ N : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, N<a →
      (∀ p∈S,p.Prime ∧ ¬p∣2^a*c) → Balanced c a S →
      h < (S.filter (fun p => p≤N ∧ p%24=7)).card := by
  obtain ⟨N,bound⟩ := uniform_exception_prefix hc (exceptionBudget c h)
  refine ⟨N,?_⟩
  intro a S large pr bal
  have beyond := bound a S large.le pr bal
  by_contra! few
  let D := S.filter (·≤N)
  have eq : D.filter (fun p => p%24=7)=S.filter (fun p => p≤N ∧ p%24=7) := by
    ext p; simp [D,and_assoc]
  have small : (D.filter (fun p => p%24=7)).card≤h := by rwa [eq]
  exact (not_lt_of_ge (prefix_exception_bound (by omega : 0<a) hc bal pr (filter_subset ..)
    (closed_size_prefix (by omega : 0<a) pr) small)) beyond

theorem uniform_seven_interval {c : ℕ} (hc : Odd c) (h L : ℕ) :
    ∃ N : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, N<a →
      (∀ p∈S,p.Prime ∧ ¬p∣2^a*c) → Balanced c a S →
      h < (S.filter (fun p => L<p ∧ p≤N ∧ p%24=7)).card := by
  obtain ⟨N,bound⟩ := uniform_seven_prefix hc (h+L+1)
  refine ⟨N,?_⟩
  intro a S large pr bal
  let W := S.filter (fun p => p≤N ∧ p%24=7)
  have full : h+L+1 < W.card := bound a S large pr bal
  let T := S.filter (fun p => L<p ∧ p≤N ∧ p%24=7)
  have split : W ⊆ range (L+1) ∪ T := by
    intro p hp
    by_cases above : L<p
    · obtain ⟨mem,lo,seven⟩ := mem_filter.mp hp
      exact mem_union_right _ (mem_filter.mpr ⟨mem,above,lo,seven⟩)
    · exact mem_union_left _ (mem_range.mpr (by omega))
  have size := (card_le_card split).trans (card_union_le _ _)
  rw [card_range] at size
  change h < T.card
  omega

end ClassSeven

namespace AnchorFork

open Finset

theorem seven_not_binary {v : ℕ} (vp : v.Prime) (seven : v%24=7) (j : ℕ) :
    ¬v ∣ 2^j+1 := by
  let : Fact v.Prime := ⟨vp⟩
  have sq : IsSquare (2 : ZMod v) := (ZMod.exists_sq_eq_two_iff (by omega : v≠2)).2 (Or.inr (by omega))
  intro dv
  have zero := (ZMod.natCast_eq_zero_iff (2^j+1) v).mpr dv
  push_cast at zero
  have neg : (2:ZMod v)^j = -1 := eq_neg_of_add_eq_zero_left zero
  have n : IsSquare (-1:ZMod v) := neg ▸ sq.pow j
  have h := (ZMod.exists_sq_eq_neg_one_iff.mp n)
  omega

theorem supplied {c a v : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*c) (bal : FixedCore.Balanced c a S)
    (hv : v∈S) (seven : v%24=7) (cut : FixedCore.sigma c<v) :
    ∃ z∈S, v<z ∧ v∣1+z ∧ ∀s∈S, v∣1+s → s=z := by
  have vp := (pr _ hv).1
  have no : ¬v∣FixedCore.sigma (2^a*c) := by
    rw [show FixedCore.sigma (2^a*c)=(2^a+1)*FixedCore.sigma c from
      Borrowed.FixedCore.sigma_power_two_times ha hc]
    intro d
    exact cut.not_ge (Nat.le_of_dvd (FixedCore.sigma_pos c)
      ((vp.dvd_mul.mp d).resolve_left (seven_not_binary vp seven a)))
  have d : v ∣ 2*(2^a*c)*(∏s∈S,s) := dvd_mul_of_dvd_right (dvd_prod_of_mem _ hv) _
  rw [←bal] at d
  obtain ⟨z,hz,dz⟩ := (vp.prime.dvd_finsetProd_iff _).mp ((vp.dvd_mul.mp d).resolve_left no)
  have odd (s) (hs : s∈S) : Odd s := by
    apply (pr _ hs).1.odd_of_ne_two
    rintro rfl
    exact (pr _ hs).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
  have below := ForkProduct.twice_child (odd z hz) (odd v hv) dz
  exact ⟨z,hz,by omega,dz,(LaterFork.onlySource_of_edge pr bal hz ⟨hv,dz⟩ (by omega)).2.2.2⟩

theorem choose_anchor {L N : ℕ} {S : Finset ℕ} (t q p r w : ℕ)
    (many : 5<(S.filter (fun v=>L<v ∧ v≤N ∧ v%24=7)).card) :
    ∃v∈S,L<v ∧ v≤N ∧ v%24=7 ∧ v∉({t,q,p,r,w}:Finset ℕ) := by
  classical
  let T := S.filter (fun v=>L<v ∧ v≤N ∧ v%24=7)
  let D : Finset ℕ := {t,q,p,r,w}
  have cap : D.card≤5 := by
    dsimp [D]
    have h (x : ℕ) (U : Finset ℕ) := card_insert_le x U
    calc
      _ ≤ ({q,p,r,w}:Finset ℕ).card+1 := h _ _
      _ ≤ (({p,r,w}:Finset ℕ).card+1)+1 := by gcongr; exact h _ _
      _ ≤ ((({r,w}:Finset ℕ).card+1)+1)+1 := by gcongr; exact h _ _
      _ ≤ (((({w}:Finset ℕ).card+1)+1)+1)+1 := by gcongr; exact h _ _
      _ = _ := by simp
  have n : ¬T⊆D := fun sub => (not_lt_of_ge ((card_le_card sub).trans cap)) many
  obtain ⟨v,m,avo⟩ := not_subset.mp n
  obtain ⟨inS,lo,up,seven⟩ := mem_filter.mp m
  exact ⟨v,inS,lo,up,seven,avo⟩

end AnchorFork

end UnitaryForkAnchorProof

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro c hc
  let L := max c (UnitaryForkAnchorProof.FixedCore.sigma c)
  obtain ⟨N,window⟩ := UnitaryForkAnchorProof.ClassSeven.uniform_seven_interval hc 5 L
  refine ⟨N,?_⟩
  intro a S large ha pr bal t q p r w
  obtain ⟨v,hv,lo,upper,seven,avoid⟩ := UnitaryForkAnchorProof.AnchorFork.choose_anchor t q p r w (window a S large pr bal)
  have vp := (pr v hv).1
  exact ⟨v,hv,upper,vp,seven,lo,UnitaryForkAnchorProof.AnchorFork.seven_not_binary vp seven,avoid,
    UnitaryForkAnchorProof.AnchorFork.supplied ha hc pr bal hv seven ((le_max_right ..).trans_lt lo)⟩
