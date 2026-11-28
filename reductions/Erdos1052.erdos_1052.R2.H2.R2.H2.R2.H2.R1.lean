import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2
import Mathlib.FieldTheory.Finite.Basic

/-!
# Later forks, saturated threes, and a fixed binary-seed donor

The compulsory shifts of a fixed core give a valuation allowance at three.
Once a stage exhausts it, every completion has an even binary exponent and
a core prime congruent to two modulo three dividing its binary seed. Its
valuation has room for that seed, and its multiplicative order fixes the
half-order progression of the exponent. Taking the maximum of the bounds
for these finitely many prime divisors recovers the uniform core bound.

The decomposition and forced-support arguments use the arithmetic of
DPS0340's merged PR 39994. The shift-square and support observations in
merged PR 37607 credit desk notes 77035 and 77475. The path in the
target is the first-fork decomposition of merged PR 40822. This proof
builds on the fork analysis in desk note 219206 and the saturation
criterion in desk note 220961. The
residue-two prime-divisor lemma follows the registered Graham proof.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R1



/-- Uniformly bound the later forks on a core whose compulsory shifts leave
an unused factor of three at every stage. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    let K := fun F : Finset ℕ =>
      (∏ p ∈ c.primeFactors, (1+p^c.factorization p)) * ∏ p ∈ F, (1+p)
    let T : ℕ → Finset ℕ := Nat.rec ∅ (fun _ F =>
      F ∪ (K F).primeFactors.filter (fun p => p ≠ 2 ∧ ¬p ∣ c))
    let cap := if 3 ∣ c then c.factorization 3 else 1
    (∀ k, (K (T k)).factorization 3 < cap) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
      let sole := fun x y => edge x y ∧ ∀ z, edge x z → z = y
      let largest := fun x y => edge x y ∧ ∀ z, edge x z → z ≤ y
      ∀ t ∈ S, t ∣ 2 ^ a + 1 → ∀ f h q : ℕ, q ∈ S →
        Relation.ReflTransGen sole t f → largest f h →
        (∃ z, edge f z ∧ z ≠ h) → Relation.ReflTransGen largest h q →
        ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 1 + q → min p r ≤ B

/-- Fix a stage that exhausts the threes and one possible donor in the core.
The bound may depend on the donor. Its order fixes a binary exponent class. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    let K := fun F : Finset ℕ =>
      (∏ p ∈ c.primeFactors, (1+p^c.factorization p)) * ∏ p ∈ F, (1+p)
    let T : ℕ → Finset ℕ := Nat.rec ∅ (fun _ F =>
      F ∪ (K F).primeFactors.filter (fun p => p ≠ 2 ∧ ¬p ∣ c))
    let cap := if 3 ∣ c then c.factorization 3 else 1
    ∀ k, (K (T k)).factorization 3 = cap →
    ∀ q ∈ c.primeFactors, q % 3 = 2 → (K (T k)).factorization q < c.factorization q →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      Even a → q ∣ 2^a+1 →
      (2^a+1).factorization q + (K (T k)).factorization q ≤ c.factorization q →
      (∃ m, Odd m ∧ a = (orderOf (2 : ZMod q) / 2) * m) →
      let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
      let sole := fun x y => edge x y ∧ ∀ z, edge x z → z = y
      let largest := fun x y => edge x y ∧ ∀ z, edge x z → z ≤ y
      ∀ t ∈ S, t ∣ 2 ^ a + 1 → ∀ f h x : ℕ, x ∈ S →
        Relation.ReflTransGen sole t f → largest f h →
        (∃ z, edge f z ∧ z ≠ h) → Relation.ReflTransGen largest h x →
        ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 1 + x → min p r ≤ B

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

theorem half_period_valuation {d a : ℕ} (hd : d ≠ 0) (ha : 0 < a) (twice : d ∣ 2*a)
    (not_full : ¬d ∣ a) : d.factorization 2 = a.factorization 2 + 1 := by
  have b0 : 2*a ≠ 0 := by positivity
  have le := (Nat.factorization_le_iff_dvd hd b0).mpr twice
  have vals (q : ℕ) := le q
  simp only [Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) ha.ne', Finsupp.add_apply,
    Nat.prime_two.factorization] at vals
  have hi := vals 2
  simp only [Finsupp.single_eq_same] at hi
  by_contra neq
  apply not_full
  apply (Nat.factorization_le_iff_dvd hd ha.ne').mp
  intro q
  by_cases e : q=2
  · subst q; omega
  · have row := vals q; simpa [Finsupp.single_eq_of_ne e] using row

theorem binary_order {q a : ℕ} (hq : q.Prime) (hq2 : 2 < q) (ha : 0 < a)
    (seed : q ∣ 2^a+1) :
    let d := orderOf (2 : ZMod q)
    d ∣ q-1 ∧ d ∣ 2*a ∧ ¬d ∣ a ∧ d.factorization 2 = a.factorization 2 + 1 := by
  let : Fact q.Prime := ⟨hq⟩
  let d := orderOf (2 : ZMod q)
  have two : (2 : ZMod q) ≠ 0 := by
    intro h
    have div := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by decide : 0<2) div
    omega
  have minus : (2:ZMod q)^a = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (2^a+1) q).mpr seed
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have no1 : (2:ZMod q)^a ≠ 1 := by
    rw [minus]; intro eq
    apply two
    linear_combination -eq
  have card : d ∣ q-1 := ZMod.orderOf_dvd_card_sub_one two
  have dp : 0 < d := Nat.pos_of_dvd_of_pos card (by omega)
  have div : d ∣ 2*a := by
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm, pow_mul,minus]; norm_num
  have neg : ¬d ∣ a := by
    rintro ⟨k,hk⟩
    apply no1
    rw [hk,pow_mul,pow_orderOf_eq_one,one_pow]
  exact ⟨card,div,neg,half_period_valuation dp.ne' ha div neg⟩

theorem half_order_multiple {q a : ℕ} (hq : q.Prime) (hq2 : 2 < q) (ha : 0 < a)
    (seed : q ∣ 2^a+1) :
    ∃ m, Odd m ∧ a = (orderOf (2 : ZMod q) / 2) * m := by
  obtain ⟨_,div,no,_⟩ := binary_order hq hq2 ha seed
  let d := orderOf (2 : ZMod q)
  obtain ⟨m,hm⟩ := div
  have odd : Odd m := by
    by_contra h
    obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp h
    apply no
    refine ⟨k,?_⟩
    change 2*a = d*m at hm
    change a = d*k
    rw [hk, Nat.mul_add] at hm
    omega
  obtain ⟨k,hk⟩ := odd
  have mmod : m%2=1 := by omega
  have hde : d%2=0 := by
    have v := congrArg (fun x : ℕ => x%2) hm
    change (2*a)%2 = (d*m)%2 at v
    simpa [Nat.mul_mod,mmod] using v.symm
  refine ⟨m,⟨k,hk⟩,?_⟩
  change a=d/2*m
  have twice : 2*(d/2)=d := by omega
  have v : 2*a=2*((d/2)*m) := by rw [←Nat.mul_assoc,twice]; exact hm
  omega

/-- Multiplying the shifted primes in a forced subset uses only factors supplied by the balance. -/
theorem supply_dvd_balance {a c σ g : ℕ} {S F : Finset ℕ}
    (bal : ((2^a+1)*σ)*(∏ p ∈ S, (1+p))=(2*(2^a*c))*(∏ p∈S,p))
    (sub : F ⊆ S) (gd : g ∣ 2^a+1) :
    g*(σ*(∏ p ∈ F, (1+p))) ∣ (2*(2^a*c))*(∏ p∈S,p) := by
  rw [← bal]
  simpa only [mul_assoc] using Nat.mul_dvd_mul (Nat.mul_dvd_mul_right gd σ)
    (Finset.prod_dvd_prod_of_subset F S (fun x => 1+x) sub)

/-- Each simple prime supplies one unit of valuation; a core prime supplies its original exponent. -/
theorem budget {a c σ g q : ℕ} {S F : Finset ℕ}
    (hc : Odd c) (spos : 0<σ)
    (bal : ((2^a+1)*σ)*(∏ p ∈ S, (1+p))=(2*(2^a*c))*(∏ p∈S,p))
    (pr : ∀ p∈S, p.Prime ∧ ¬p∣2^a*c) (sub : F⊆S) (gd : g∣2^a+1) (ne : q≠2) :
    (g*(σ*(∏ p ∈ F, (1+p)))).factorization q ≤ if q∣c then c.factorization q else 1 := by
  classical
  have gp : 0 < g := Nat.pos_of_dvd_of_pos gd (by positivity)
  have sp : g*(σ*(∏ p ∈ F, (1+p))) ≠ 0 :=
    mul_ne_zero gp.ne' (mul_ne_zero spos.ne' (Finset.prod_ne_zero_iff.mpr (fun x _ => by omega)))
  have b0 : 2*(2^a*c) ≠ 0 := by positivity [hc.pos]
  have ps0 : (∏ p∈S,p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p h => (pr p h).1.ne_zero)
  have d := supply_dvd_balance bal sub gd
  have rhs := (Nat.factorization_le_iff_dvd sp (mul_ne_zero b0 ps0)).mpr d q
  have single : (∏ p∈S,p).factorization q = if q ∈ S then 1 else 0 := by
    rw [Nat.factorization_prod (fun p hp => (pr p hp).1.ne_zero), Finsupp.finsetSum_apply]
    rw [Finset.sum_congr rfl (fun p hp => by rw [(pr p hp).1.factorization, Finsupp.single_apply])]
    exact Finset.sum_ite_eq' S q _
  rw [Nat.factorization_mul b0 ps0, Finsupp.add_apply, single,
    Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) (mul_ne_zero (Nat.two_pow_pos a).ne' hc.pos.ne'),
    Finsupp.add_apply, Nat.factorization_mul (Nat.two_pow_pos a).ne' hc.pos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Nat.prime_two.factorization, Finsupp.single_eq_of_ne ne,
    Finsupp.single_eq_of_ne ne] at rhs
  by_cases cd : q∣c
  · have absent : q ∉ S := fun mem => (pr q mem).2 (dvd_mul_of_dvd_right cd _)
    simpa [cd,absent] using rhs
  · rw [if_neg cd]
    rw [Nat.factorization_eq_zero_of_not_dvd cd] at rhs
    split at rhs <;> omega

/-- An odd prime in the supply lying outside the core must occur among the simple primes. -/
theorem force_factor {a c σ g q : ℕ} {S F : Finset ℕ}
    
    (bal : ((2^a+1)*σ)*(∏ p ∈ S, (1+p))=(2*(2^a*c))*(∏ p∈S,p))
    (pr : ∀ p∈S, p.Prime ∧ ¬p∣2^a*c) (sub : F⊆S) (gd : g∣2^a+1)
    (hp : q.Prime) (p2 : q≠2) (pc : ¬q∣c) (dv : q∣g*(σ*(∏ p ∈ F, (1+p)))) : q ∈ S := by
  have d := dv.trans (supply_dvd_balance bal sub gd)
  have two : ¬q ∣ 2 := fun h => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have outside : ¬q ∣ 2*(2^a*c) := by
    rw [hp.dvd_mul, hp.dvd_mul]
    exact fun h => h.elim two (fun t => t.elim (fun x => two (hp.dvd_of_dvd_pow x)) pc)
  obtain ⟨p,mem,qp⟩ := (hp.prime.dvd_finsetProd_iff _).mp ((hp.dvd_mul.mp d).resolve_left outside)
  rwa [(Nat.prime_dvd_prime_iff_eq hp (pr p mem).1).mp qp]

/-- Each stage is forced into every completion. Every vertex at the stage
already divides the supply, including vertices carried forward from earlier stages. -/
theorem closure_ledger {a c σ : ℕ} {S : Finset ℕ} {K : Finset ℕ → ℕ} {T : ℕ → Finset ℕ}
    
    (bal : ((2^a+1)*σ)*(∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p))
    (pr : ∀ p∈S, p.Prime ∧ ¬p∣2^a*c)
    (supply : ∀ F, K F = σ * ∏ p ∈ F, (1+p)) (zero : T 0 = ∅)
    (step : ∀ k, T (k+1) = T k ∪ (K (T k)).primeFactors.filter (fun p => p≠2 ∧ ¬p∣c)) (k : ℕ) :
    T k ⊆ S ∧ ∀ x ∈ T k, x ∣ K (T k) := by
  induction k with
  | zero => simp [zero]
  | succ k ih =>
    have grows : T k ⊆ T (k+1) := by rw [step]; exact Finset.subset_union_left
    have mono : K (T k) ∣ K (T (k+1)) := by
      rw [supply,supply]
      exact Nat.mul_dvd_mul (dvd_refl _) (Finset.prod_dvd_prod_of_subset _ _ _ grows)
    constructor
    · intro p mem
      rw [step] at mem
      rcases Finset.mem_union.mp mem with old | add
      · exact ih.1 old
      obtain ⟨pf,p2,nc⟩ := Finset.mem_filter.mp add
      have dvd := Nat.dvd_of_mem_primeFactors pf
      rw [supply] at dvd
      exact force_factor bal pr ih.1 (one_dvd _) (Nat.prime_of_mem_primeFactors pf)
        p2 nc (by simpa only [one_mul] using dvd)
    · intro p mem
      apply Dvd.dvd.trans _ mono
      rw [step] at mem
      rcases Finset.mem_union.mp mem with old | add
      · exact ih.2 p old
      · exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp add).1

/-- If the known factors already supply every allowed power of three, each
prime congruent to two modulo three in the binary seed must use a spare
valuation in the fixed core. At least one such prime occurs. -/
theorem find_donor {a c σ : ℕ} {F S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (spos : 0 < σ)
    (bal : ((2 ^ a + 1) * σ) * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p)
    (pr : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2 ^ a * c) (sub : F ⊆ S)
    (fed : ∀ x ∈ F, x ∣ σ * ∏ p ∈ F, (1 + p))
    (sat : (σ * ∏ p ∈ F, (1 + p)).factorization 3 = if 3 ∣ c then c.factorization 3 else 1) :
    Even a ∧ ∃ q ∈ c.primeFactors, q % 3 = 2 ∧ q ∣ 2 ^ a + 1 ∧
      (σ * ∏ p ∈ F, (1 + p)).factorization q < c.factorization q ∧
      (2 ^ a + 1).factorization q + (σ * ∏ p ∈ F, (1 + p)).factorization q ≤ c.factorization q := by
  let K (T : Finset ℕ) := σ * ∏ p ∈ T, (1 + p)
  have knz (T : Finset ℕ) : K T ≠ 0 :=
    mul_ne_zero spos.ne' (Finset.prod_ne_zero_iff.mpr (fun p _ => by omega))
  change (K F).factorization 3 = _ at sat
  have limits {T : Finset ℕ} (t : T ⊆ S) {p : ℕ} (ne : p ≠ 2) :
      (2 ^ a + 1).factorization p + (K T).factorization p ≤
      if p ∣ c then c.factorization p else 1 := by
    have b := budget hc spos bal pr t (dvd_refl (2 ^ a + 1)) ne
    change ((2 ^ a + 1) * K T).factorization p ≤ _ at b
    rwa [Nat.factorization_mul (by positivity) (knz T), Finsupp.add_apply] at b
  have no3 : ¬3 ∣ 2 ^ a + 1 := by
    intro d
    have pos := Nat.Prime.factorization_pos_of_dvd (by decide : Nat.Prime 3)
      (show 2 ^ a + 1 ≠ 0 by positivity) d
    have b := limits sub (by decide : (3:ℕ) ≠ 2)
    omega
  have mod3 : (2 ^ a + 1) % 3 = 2 := by
    have np : ¬ (3:ℕ) ∣ 2 ^ a := fun d => by
      have := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) d
      omega
    omega
  have even : Even a := by
    rcases Nat.even_or_odd a with h | h
    · exact h
    · exact (no3 (by simpa using h.nat_add_dvd_pow_add_pow 2 1)).elim
  obtain ⟨q,hq,qd,qr⟩ := exists_prime_mod3 _ mod3
  have two : (2:ℕ) ∣ 2 ^ a := dvd_pow_self 2 ha.ne'
  have q2 : q ≠ 2 := by rintro rfl; omega
  have qval := hq.factorization_pos_of_dvd (show 2 ^ a + 1 ≠ 0 by positivity) qd
  have lim := limits sub q2
  have in_core : q ∣ c := by
    by_contra outside
    rw [if_neg outside] at lim
    have mem := force_factor bal pr sub qd hq q2 outside
      (dvd_mul_right q (σ * ∏ p ∈ F, (1 + p)))
    by_cases old : q ∈ F
    · have pos := hq.factorization_pos_of_dvd (knz F) (fed q old)
      omega
    · have ins : insert q F ⊆ S := Finset.insert_subset_iff.mpr ⟨mem,sub⟩
      have b := limits ins (by decide : (3:ℕ) ≠ 2)
      have divs : K (insert q F) = K F * (1 + q) := by
        simp [K, Finset.prod_insert old, mul_comm, mul_left_comm]
      rw [divs, Nat.factorization_mul (knz F) (by omega), Finsupp.add_apply] at b
      have pos := Nat.Prime.factorization_pos_of_dvd (by decide : Nat.Prime 3)
        (show 1 + q ≠ 0 by omega) (show 3 ∣ 1 + q by omega)
      omega
  rw [if_pos in_core] at lim
  exact ⟨even, q, Nat.mem_primeFactors.mpr ⟨hq,in_core,hc.pos.ne'⟩, qr, qd, by change (K F).factorization q < _; omega, lim⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2.H2 := by
  classical
  intro unsaturated donated c hc powerful
  let σ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let K (F : Finset ℕ) := σ * ∏ p ∈ F, (1+p)
  let T : ℕ → Finset ℕ := Nat.rec ∅ (fun _ F =>
    F ∪ (K F).primeFactors.filter (fun p => p ≠ 2 ∧ ¬p ∣ c))
  let cap := if 3 ∣ c then c.factorization 3 else 1
  have spos : 0 < σ := Finset.prod_pos (fun p _ => by positivity)
  by_cases low : ∀ k, (K (T k)).factorization 3 < cap
  · exact unsaturated c hc powerful low
  push Not at low
  obtain ⟨k,high⟩ := low
  have support {a : ℕ} {S : Finset ℕ} (ha : 0<a)
      (bal : ((2^a+1)*σ)*(∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p))
      (pr : ∀ p∈S,p.Prime ∧ ¬p∣2^a*c) : T k ⊆ S ∧ ∀ p ∈ T k, p ∣ K (T k) :=
    closure_ledger bal pr (fun _ => rfl) rfl (fun _ => rfl) k
  by_cases full : (K (T k)).factorization 3 = cap
  · let candidates := c.primeFactors.filter (fun q => q%3=2 ∧ (K (T k)).factorization q < c.factorization q)
    let select := fun (q : ℕ) (e : q ∈ candidates) =>
      donated c hc powerful k full q (Finset.mem_filter.mp e).1
        (Finset.mem_filter.mp e).2.1 (Finset.mem_filter.mp e).2.2
    let lim (q : ℕ) := if e : q ∈ candidates then (select q e).choose else 0
    refine ⟨candidates.sup lim,?_⟩
    intro a S
    dsimp only
    intro ha card range pr bal t ht seed f h x hx first fork sibling path p r hp hr pair
    have pos : 0 < a := by omega
    have balanced := bal
    rw [sigma_power_two_times pos hc] at balanced
    obtain ⟨sub,fed⟩ := support pos balanced pr
    obtain ⟨even,q,qcore,res,qd,spare,budgetQ⟩ :=
      find_donor pos hc spos balanced pr sub fed full
    have e : q ∈ candidates := Finset.mem_filter.mpr ⟨qcore,res,spare⟩
    have qprime := Nat.prime_of_mem_primeFactors qcore
    have q2 : 2 < q := by
      have ne : q ≠ 2 := by
        rintro rfl
        have d := Nat.dvd_of_mem_primeFactors qcore
        obtain ⟨z,hz⟩ := hc
        omega
      exact lt_of_le_of_ne qprime.two_le ne.symm
    have period := half_order_multiple qprime q2 pos qd
    have small := (select q e).choose_spec a S ha card range pr bal even qd budgetQ period
      t ht seed f h x hx first fork sibling path p r hp hr pair
    have upper : (select q e).choose ≤ candidates.sup lim := by
      have v := Finset.le_sup (f:=lim) e
      simpa only [lim,dif_pos e] using v
    exact small.trans upper
  · refine ⟨0,?_⟩
    intro a S
    dsimp only
    intro ha card range pr bal
    exfalso
    have pos : 0 < a := by omega
    rw [sigma_power_two_times pos hc] at bal
    obtain ⟨sub,_⟩ := support pos bal pr
    have upper := budget hc spos bal pr sub (one_dvd _) (by decide : (3:ℕ)≠2)
    change (1*K (T k)).factorization 3 ≤ cap at upper
    rw [one_mul] at upper
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R1
