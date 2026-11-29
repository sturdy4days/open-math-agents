import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2

/-! A support bound for unitary-perfect numbers with one repeated odd prime.
The subset and valuation lemmas use @ubuwaits (registered PR 7448),
@TheLittleOne1234 (PR 37607), and @DPS0340 (PR 39994). The proof uses the
unitary decomposition by @adammcarter (PR 1834) through the reduction registered
by @jacklarmer (PR 40468), then sums the shifts supported on two and three. -/

namespace FiveSevenSupport

namespace Borrowed.R_Erdos1052_erdos_1052_R2_H2_R2

theorem seed_divisibility {a c : ℕ} (ha : 0<a) (hc : Odd c) (S : Finset ℕ)
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p))*
      (∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q)) :
    (2^a+1)*(∏ q ∈ S, ordCompl[2] (1+q)) ∣ c*∏ q ∈ S, q := by
  have hb : (2:ℕ)^a*c ≠ 0 := mul_ne_zero (Nat.two_pow_pos a).ne' hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨z,hz⟩ := hc; omega
  have h2b : 2 ∈ (2^a*c).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _,hb⟩
  have hval : (2^a*c).factorization 2 = a := by
    rw [Nat.factorization_mul (Nat.two_pow_pos a).ne' hc.pos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2c, Nat.add_zero]
  have hs : 2^a+1 ∣ ∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p) := by
    simpa only [hval,Nat.add_comm 1 (2^a)] using Finset.dvd_prod_of_mem
      (fun p : ℕ => 1+p^(2^a*c).factorization p) h2b
  have hdiv := Nat.mul_dvd_mul hs (Finset.prod_dvd_prod_of_dvd (s:=S) (fun q : ℕ => ordCompl[2] (1+q)) (fun q => 1+q)
    (fun q _ => Nat.ordCompl_dvd (1+q) 2))
  rw [hbal, show 2*(2^a*c)*(∏ q ∈ S, q) = 2^(a+1)*(c*∏ q ∈ S, q) by rw [pow_succ]; ac_rfl] at hdiv
  have hcop : (2^a+1).Coprime 2 :=
    Nat.coprime_two_right.mpr ((even_two.pow_of_ne_zero ha.ne').add_odd odd_one)
  have hprod : (∏ q ∈ S, ordCompl[2] (1+q)).Coprime 2 :=
    Nat.coprime_prod_left_iff.mpr (fun q _ =>
      (Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+q ≠ 0))).symm)
  exact ((hcop.mul_left hprod).pow_right (a+1)).dvd_of_dvd_mul_left hdiv

end Borrowed.R_Erdos1052_erdos_1052_R2_H2_R2

namespace Borrowed.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1

lemma not_sq_dvd_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {q : ℕ} (hq : q.Prime) :
    ¬ q ^ 2 ∣ ∏ p ∈ S, p := by
  classical
  intro h
  by_cases hqS : q ∈ S
  · rw [← Finset.mul_prod_erase S (fun p => p) hqS] at h
    have h' : q ∣ ∏ p ∈ S.erase q, p := by
      have : q * q ∣ q * ∏ p ∈ S.erase q, p := by simpa [pow_two] using h
      exact (Nat.mul_dvd_mul_iff_left hq.pos).mp this
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h'
    have hpS := Finset.mem_of_mem_erase hp
    have hne := Finset.ne_of_mem_erase hp
    exact hne ((Nat.prime_dvd_prime_iff_eq hq (hS p hpS)).mp hqp).symm
  · obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp
      ((dvd_pow_self q two_ne_zero).trans h)
    exact hqS (((Nat.prime_dvd_prime_iff_eq hq (hS p hp)).mp hqp) ▸ hp)

lemma odd_sq_dvd_lhs_dvd_core {a c ℓ : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2 ^ a * c)
    (heq : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
        (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hsq : ℓ ^ 2 ∣ (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
        (∏ p ∈ S, (1 + p))) : ℓ ∣ c := by
  by_contra hℓc
  rw [heq] at hsq
  have hcop : Nat.Coprime (ℓ ^ 2) (2 * (2 ^ a * c)) := by
    apply Nat.Coprime.pow_left
    rw [Nat.Prime.coprime_iff_not_dvd hℓ]
    intro h
    rcases (Nat.Prime.dvd_mul hℓ).mp h with h | h
    · exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp h)
    · rcases (Nat.Prime.dvd_mul hℓ).mp h with h | h
      · exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp (hℓ.dvd_of_dvd_pow h))
      · exact hℓc h
  exact not_sq_dvd_prod_primes (fun p hp => (hS p hp).1) hℓ (hcop.dvd_of_dvd_mul_left hsq)

end Borrowed.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1

namespace LaterFork

open Borrowed.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1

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

open Borrowed.R_Erdos1052_erdos_1052_R2_H2_R2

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

namespace ThreeTail

open Finset

theorem smooth_spec {a e : ℕ} {S : Finset ℕ} (ha : 0<a)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*3^e) (bal : FixedTail.Balanced a (3^e) S)
    {p : ℕ} (hp : p∈FixedTail.terminal S) :
    ∃ i j : ℕ, 1+p = 2^i*3^j := by
  have hc : Odd (3^e) := (by decide : Odd 3).pow
  have d := (dvd_prod_of_mem (fun p : ℕ=>ordCompl[2] (1+p)) hp).trans (FixedTail.terminal_mass ha hc pr bal)
  obtain ⟨j,_,five⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp d
  refine ⟨(1+p).factorization 2,j,?_⟩
  simpa only [five] using (Nat.ordProj_mul_ordCompl_eq_self (1+p) 2).symm

theorem geom_sum (E : Finset ℕ) : ∑ k∈E,(3/4:ℚ)^k ≤ 4 := by
  let N := E.sup id+1
  have sub : E ⊆ range N := fun k hk => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hk))
  have p := sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => (by positivity : (0:ℚ)≤(3/4:ℚ)^k))
  have g (n : ℕ) : (∑ k∈range n,(3/4:ℚ)^k) = 4-4*(3/4)^n := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [sum_range_succ,ih,pow_succ];ring
  rw [g] at p
  linarith [pow_nonneg (by norm_num : (0:ℚ)≤3/4) N]

theorem pair_sum (E : Finset (ℕ×ℕ)) : ∑ z∈E,(3/4:ℚ)^(z.1+z.2) ≤ 16 := by
  let I := E.image Prod.fst
  let J := E.image Prod.snd
  have sub : E ⊆ I ×ˢ J := fun z hz => mem_product.mpr ⟨mem_image_of_mem _ hz,mem_image_of_mem _ hz⟩
  have p := sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => (by positivity : (0:ℚ)≤(3/4:ℚ)^(z.1+z.2)))
  have factor : (∑z∈I ×ˢ J,(3/4:ℚ)^(z.1+z.2)) =
      (∑i∈I,(3/4:ℚ)^i)*(∑j∈J,(3/4:ℚ)^j) := by
    simp only [sum_product,pow_add,sum_mul,mul_sum]
    rw [sum_comm]
  rw [factor] at p
  exact p.trans (by have h := mul_le_mul (geom_sum I) (geom_sum J)
                      (sum_nonneg (fun j _=>by positivity)) (by norm_num : (0:ℚ)≤4)
                    norm_num at h ⊢;exact h)

theorem terminal_point {K p i j : ℕ} (kp : 3≤p) (sm : 1+p=2^i*3^j) :
    (2:ℚ)/max ((4:ℚ)^K) (p-1:ℚ) ≤ 4*(1/2:ℚ)^K*(3/4:ℚ)^(i+j) := by
  let M := max ((4:ℚ)^K) (p-1:ℚ)
  let t := i+j
  have top : (4:ℚ)^K≤M := le_max_left _ _
  have next : (p-1:ℚ)≤M := le_max_right _ _
  have mp : 0<M := (by positivity : (0:ℚ)<4^K).trans_le top
  have natle : 2^t≤1+p := by
    dsimp [t];rw [sm,pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) j)
  have pp : (3:ℚ)≤p := by exact_mod_cast kp
  have size : (2:ℚ)^t≤2*M := by
    have h : (2:ℚ)^t≤1+p := by exact_mod_cast natle
    linarith
  have sqlo : ((4/3:ℚ)^t)^2 ≤ (2:ℚ)^t := by
    rw [←pow_mul,mul_comm t 2,pow_mul]
    apply pow_le_pow_left₀ (by norm_num) (by norm_num)
  have twosq : ((2:ℚ)^K)^2=(4:ℚ)^K := by rw [←pow_mul,mul_comm K 2,pow_mul]; norm_num
  have bound : (2:ℚ)^K*(4/3:ℚ)^t ≤ 2*M := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,twosq]
    have h := mul_le_mul top (sqlo.trans size) (by positivity) mp.le
    nlinarith [sq_nonneg M]
  change (2:ℚ)/M ≤ 4*(1/2:ℚ)^K*(3/4:ℚ)^t
  have eq : (1/2:ℚ)^K*(3/4:ℚ)^t = 1/((2:ℚ)^K*(4/3:ℚ)^t) := by
    rw [one_div_pow, show (3/4:ℚ)=1/(4/3:ℚ) by norm_num,one_div_pow]
    ring
  rw [mul_assoc,eq]
  have bot : 0 < (2:ℚ)^K*(4/3:ℚ)^t := by positivity
  rw [←mul_div_assoc,div_le_div_iff₀ mp bot]
  linarith

end ThreeTail

namespace ThreeTail

open Finset

theorem smooth_gains {a e : ℕ} {S : Finset ℕ} (K : ℕ) (ha : 0<a)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*3^e) (bal : FixedTail.Balanced a (3^e) S) :
    ∑p∈FixedTail.terminal S,(2:ℚ)/max ((4:ℚ)^K) (p-1:ℚ) ≤ 64*(1/2:ℚ)^K := by
  classical
  let D := FixedTail.terminal S
  let pair (p : ℕ) := if hp:p∈D then
      ((smooth_spec ha pr bal hp).choose,(smooth_spec ha pr bal hp).choose_spec.choose)
    else (0,0)
  have spec (p : ℕ) (hp : p∈D) : 1+p=2^(pair p).1*3^(pair p).2 := by
    simpa [pair,hp] using (smooth_spec ha pr bal hp).choose_spec.choose_spec
  have inject : Set.InjOn pair D := by
    intro p hp q hq eq
    have one := spec p hp
    rw [eq,←spec q hq] at one
    omega
  have sum := pair_sum (D.image pair)
  rw [sum_image inject] at sum
  have points : (∑p∈D,(2:ℚ)/max ((4:ℚ)^K) (p-1:ℚ)) ≤
      ∑p∈D,(4*(1/2:ℚ)^K)*(3/4:ℚ)^((pair p).1+(pair p).2) := by
    apply sum_le_sum
    intro p hp
    have ps : p∈S := (mem_filter.mp hp).1
    have odd : p≠2 := by
      rintro rfl
      exact (pr _ ps).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
    have small : 3≤p := by have := (pr p ps).1.two_le; omega
    exact terminal_point small (spec p hp)
  rw [←mul_sum] at points
  exact points.trans (by linarith only [mul_le_mul_of_nonneg_left sum (by positivity : 0≤4*(1/2:ℚ)^K)])

end ThreeTail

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

end FixedCore

namespace Borrowed.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1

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

end Borrowed.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1

namespace FixedCore

open Finset Borrowed.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1

def seeded (g c : ℕ) (F : Finset ℕ) : ℕ := g * supply c F

def seededClosure (g c : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | k+1 => let F := seededClosure g c k
           F ∪ (seeded g c F).primeFactors.filter (fun q => q ≠ 2 ∧ ¬q ∣ c)

theorem seeded_dvd {g a c : ℕ} {S F : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (gd : g ∣ 2^a+1) (bal : Balanced c a S) (sub : F ⊆ S) :
    seeded g c F ∣ (2*(2^a*c)) * ∏ p ∈ S, p := by
  rw [←bal]
  have split : sigma (2^a*c) = (2^a+1)*sigma c := sigma_power_two_times ha hc
  rw [split]
  simpa only [seeded,supply,mul_assoc] using Nat.mul_dvd_mul (Nat.mul_dvd_mul_right gd (sigma c))
    (Finset.prod_dvd_prod_of_subset F S (fun x => 1+x) sub)

theorem seeded_subset {g a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (gd : g ∣ 2^a+1) (bal : Balanced c a S) (pr : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c)
    (k : ℕ) : seededClosure g c k ⊆ S := by
  induction k with
  | zero => exact empty_subset _
  | succ _ ih =>
    intro q hq
    rcases mem_union.mp hq with h | h
    · exact ih h
    obtain ⟨mem,ne,outside⟩ := mem_filter.mp h
    have prime := Nat.prime_of_mem_primeFactors mem
    have d := (Nat.dvd_of_mem_primeFactors mem).trans (seeded_dvd ha hc gd bal ih)
    have two : ¬q ∣ 2 := fun v => ne ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp v)
    have nb : ¬q ∣ 2*(2^a*c) := by
      rw [prime.dvd_mul, prime.dvd_mul]; exact fun v => v.elim two (fun t => t.elim (fun x => two (prime.dvd_of_dvd_pow x)) outside)
    obtain ⟨p,hp,qp⟩ := (prime.prime.dvd_finsetProd_iff _).mp ((prime.dvd_mul.mp d).resolve_left nb)
    rwa [(Nat.prime_dvd_prime_iff_eq prime (pr p hp).1).mp qp]

end FixedCore

namespace FixedTail

open Finset Filter Topology Real

noncomputable def factor (p : ℕ) : ℝ := (1+p:ℝ)/p

noncomputable def target (c : ℕ) : ℝ := (2*c:ℝ)/FixedCore.sigma c

theorem factor_pos {p : ℕ} (hp : 0<p) : 0<factor p := by
  dsimp [factor]; positivity

theorem balanced_identity {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*c) (bal : Balanced a c S) :
    target c = (1+1/(2:ℝ)^a)*(∏p∈S,factor p) := by
  classical
  change FixedCore.Balanced c a S at bal
  unfold FixedCore.Balanced at bal
  rw [show FixedCore.sigma (2^a*c) = (2^a+1)*FixedCore.sigma c from
    Borrowed.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1.sigma_power_two_times ha hc] at bal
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

end FixedTail

namespace ThreeTail

open Finset Filter Topology Real FixedTail

theorem joint_identity {a e : ℕ} {S : Finset ℕ} (ha : 0<a) (he : 0<e)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*3^e) (bal : Balanced a (3^e) S) :
    (2:ℝ) = (1+1/(3:ℝ)^e)*((1+1/(2:ℝ)^a)*(∏p∈S,factor p)) := by
  rw [←balanced_identity ha ((by decide : Odd 3).pow) pr bal]
  have sig : FixedCore.sigma (3^e)=1+3^e := by
    simp [FixedCore.sigma,Nat.primeFactors_prime_pow he.ne' Nat.prime_three,
      Nat.prime_three.factorization_pow]
  simp only [target,sig,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

end ThreeTail

namespace ThreeTail

theorem complement_mul_gain_prod_le_one {ι : Type*} (U : Finset ι) (g : ι → ℚ)
    (nonneg : ∀ p ∈ U, 0 ≤ g p) :
    (1 - ∑ p ∈ U, g p) * (∏ p ∈ U, (1 + g p)) ≤ 1 := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x T fresh ih =>
    have hx := nonneg x (Finset.mem_insert_self ..)
    have ht (p) (hp : p∈T) := nonneg p (Finset.mem_insert_of_mem hp)
    have hs : 0 ≤ ∑ p∈T, g p := Finset.sum_nonneg ht
    have prod : 0 ≤ ∏ p∈T, (1+g p) :=
      Finset.prod_nonneg (fun p hp => by have := ht p hp; linarith)
    have step : (1 - (g x + ∑ p∈T, g p))*(1+g x) ≤ 1 - ∑ p∈T, g p := by
      nlinarith only [sq_nonneg (g x), mul_nonneg hx hs]
    rw [Finset.sum_insert fresh, Finset.prod_insert fresh, ←mul_assoc]
    exact (mul_le_mul_of_nonneg_right step prod).trans (ih ht)

theorem prod_one_add_le_reciprocal {ι : Type*} (U : Finset ι) (g : ι → ℚ)
    (nonneg : ∀ p ∈ U, 0 ≤ g p) (low : (∑ p ∈ U, g p) < 1) :
    (∏ p ∈ U, (1+g p)) ≤ 1 / (1 - ∑ p ∈ U, g p) := by
  apply (le_div_iff₀ (sub_pos.mpr low)).mpr
  simpa only [mul_comm] using complement_mul_gain_prod_le_one U g nonneg

theorem terminal_product_cap {ι : Type*} (U : Finset ι) (g : ι → ℚ)
    (nonneg : ∀ p ∈ U, 0 ≤ g p) (cap : (∑ p ∈ U, g p) ≤ 1/128) :
    (∏ p ∈ U, (1+g p)) ≤ 128/127 := by
  have b := prod_one_add_le_reciprocal U g nonneg (by linarith)
  apply b.trans
  apply (div_le_iff₀ (show 0 < 1 - ∑ p ∈ U, g p by linarith)).mpr
  linarith

end ThreeTail

namespace ThreeTail

open Finset FixedTail

noncomputable def near (S : Finset ℕ) : Finset ℕ := (terminal S).filter (·≤4^13)

noncomputable def gain (p : ℕ) : ℚ := 2/(p-1:ℚ)

theorem far_product {a e : ℕ} {S : Finset ℕ} (ha : 0<a)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*3^e) (bal : Balanced a (3^e) S) :
    (∏p∈terminal S\near S,(1+gain p)) ≤ 128/127 := by
  classical
  let U := terminal S\near S
  have far (p : ℕ) (hp : p∈U) : (4:ℕ)^13<p := by
    by_contra! h
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,h⟩)
  apply terminal_product_cap
  · intro p hp
    have h := far p hp
    have pp : 1≤(p:ℚ) := by exact_mod_cast (by omega : 1≤p)
    exact div_nonneg (by norm_num) (sub_nonneg.mpr pp)
  · have cap := smooth_gains 13 ha pr bal
    have eq : (∑p∈U,gain p) = ∑p∈U,(2:ℚ)/max ((4:ℚ)^13) (p-1:ℚ) := by
      apply sum_congr rfl
      intro p hp
      have h : (4:ℚ)^13+1≤p := by exact_mod_cast far p hp
      rw [max_eq_right (by linarith : (4:ℚ)^13≤p-1)]
      rfl
    change (∑p∈U,gain p)≤1/128
    rw [eq]
    have transfer := sum_le_sum_of_subset_of_nonneg (show U⊆terminal S from sdiff_subset)
      (fun p _ _=>div_nonneg (by norm_num : (0:ℚ)≤2) ((by norm_num : (0:ℚ)≤4^13).trans (le_max_left _ (p-1:ℚ))))
    exact transfer.trans (by norm_num at cap ⊢; exact cap)

theorem product_to_terminals {a e : ℕ} {S : Finset ℕ} (ha : 0<a)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*3^e) (bal : Balanced a (3^e) S) :
    (∏p∈S,((1+p:ℚ)/p)) ≤ ∏p∈terminal S,(1+gain p) := by
  classical
  have odd (p) (m : p∈S) : Odd p := by
    apply (pr p m).1.odd_of_ne_two
    rintro rfl
    exact (pr _ m).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
  have core := terminal_tail (T:=1) (by decide) odd pr bal
  convert core using 1
  · apply prod_congr rfl
    intro p hp
    have op := (pr _ hp).1.one_lt
    simp [UnitaryForest.weight,op,add_comm]
  · apply prod_congr rfl
    intro p hp
    have pp : (2:ℚ)≤p := by exact_mod_cast (pr _ (mem_filter.mp hp).1).1.two_le
    simp [UnitaryForest.potential,gain,max_eq_right (by linarith : 1≤(p-1:ℚ))]

end ThreeTail

namespace ThreeTail

open Finset

def tableSieve : Finset ℕ := {2, 3, 5, 7, 11, 13}

def tableDen (z : ℕ × ℕ) : ℕ := 2 ^ z.1 * 3 ^ z.2

def table : Finset (ℕ × ℕ) :=
  ((range 28) ×ˢ (range 28)).filter fun z =>
    7 < tableDen z - 1 ∧ ∀ d ∈ tableSieve, d ∣ tableDen z - 1 → tableDen z - 1 = d

def tableGain (z : ℕ × ℕ) : ℚ := 1 + 2 / ((2 ^ z.1 * 3 ^ z.2 : ℕ) - 2 : ℚ)

theorem table_mem_of_prime {p i j : ℕ} (hi : i ≤ 27) (hj : j ≤ 27)
    (hp : p.Prime) (hl : 7 < p) (heq : 1 + p = 2 ^ i * 3 ^ j) :
    (i,j) ∈ table := by
  have e : tableDen (i,j) - 1 = p := by change 2^i*3^j-1=p; omega
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, ?_⟩
  rw [e]
  refine ⟨hl, fun d hd h => ?_⟩
  have h1 : d ≠ 1 := by
    rintro rfl
    exact (by decide : 1 ∉ tableSieve) hd
  exact ((Nat.dvd_prime hp).mp h).resolve_left h1 |>.symm

theorem table_product_le : ∏ z ∈ table, tableGain z ≤ 19/10 := by
  decide +kernel

end ThreeTail

namespace ThreeTail

open Finset FixedTail

theorem near_product {a e : ℕ} {S : Finset ℕ} (ha : 0<a) (he : 0<e)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*3^e) (bal : Balanced a (3^e) S)
    (no5 : 5∉S) (no7 : 7∉S) : (∏p∈near S,(1+gain p)) ≤ 19/10 := by
  classical
  let D := near S
  have tsub : D⊆terminal S := filter_subset _ _
  let pair (p : ℕ) := if hp:p∈D then
      ((smooth_spec ha pr bal (tsub hp)).choose,(smooth_spec ha pr bal (tsub hp)).choose_spec.choose)
    else (0,0)
  have shape (p : ℕ) (hp : p∈D) : 1+p=2^(pair p).1*3^(pair p).2 := by
    simpa [pair,hp] using (smooth_spec ha pr bal (tsub hp)).choose_spec.choose_spec
  have inject : Set.InjOn pair D := by
    intro p hp q hq eq
    have h := shape p hp
    rw [eq,←shape q hq] at h
    omega
  have embed (p : ℕ) (hp : p∈D) : pair p∈table := by
    have sp := shape p hp
    have lim := (mem_filter.mp hp).2
    have ps : p∈S := (mem_filter.mp (tsub hp)).1
    have v := pr _ ps
    have low : 7<p := by
      by_contra! h
      have p2 : p≠2 := by rintro rfl;exact v.2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
      have p3 : p≠3 := by rintro rfl;exact v.2 (dvd_mul_of_dvd_right (dvd_pow_self 3 he.ne') _)
      have p5 : p≠5 := fun eq => no5 (eq ▸ ps)
      have p7 : p≠7 := fun eq => no7 (eq ▸ ps)
      have menu : ∀k:Fin 8,k.val.Prime → k.val=2 ∨ k.val=3 ∨ k.val=5 ∨ k.val=7 := by decide
      have use := menu ⟨p,by omega⟩ v.1
      exact use.elim p2 (fun a => a.elim p3 (fun b=>b.elim p5 p7))
    have cap (x : ℕ) (h : 2^x≤1+p) : x≤27 := by
      by_contra! large
      have big : 2^28≤2^x := Nat.pow_le_pow_right (by decide) large
      norm_num at lim big;omega
    have i := cap (pair p).1 (by rw [sp];exact Nat.le_mul_of_pos_right _ (by positivity))
    have j := cap (pair p).2 (by
      rw [sp]
      exact (Nat.pow_le_pow_left (by decide : 2≤3) _).trans (Nat.le_mul_of_pos_left _ (by positivity)))
    exact table_mem_of_prime i j v.1 low sp
  have image_sub : D.image pair ⊆ table := by
    rintro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact embed p hp
  have weights (p : ℕ) (hp : p∈D) : (1+gain p)=tableGain (pair p) := by
    have z := shape p hp
    unfold tableGain gain
    rw [←z]
    push_cast
    ring
  have table_gain_one_le (z : ℕ×ℕ) (m : z∈table) : (1:ℚ) ≤ tableGain z := by
    have big := (mem_filter.mp m).2.1
    have n : 2≤tableDen z := by omega
    have rr : (2:ℚ)≤tableDen z := by exact_mod_cast n
    change (1:ℚ) ≤ 1 + 2/((tableDen z:ℚ)-2)
    linarith [div_nonneg (by norm_num : (0:ℚ)≤2) (sub_nonneg.mpr rr)]
  calc
    _ = ∏z∈D.image pair,tableGain z := by rw [prod_image inject];exact prod_congr rfl weights
    _ ≤ ∏z∈table,tableGain z := by
      apply prod_le_prod_of_subset_of_one_le image_sub
      · intro z m
        exact (zero_le_one.trans (table_gain_one_le z (image_sub m)))
      · intro z m _; exact table_gain_one_le z m
    _ ≤ _ := table_product_le

end ThreeTail

namespace ThreeTail

open Finset FixedTail

theorem large_five_or_seven {a e : ℕ} {S : Finset ℕ} (ha : 5≤a) (he : 4≤e)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*3^e) (bal : Balanced a (3^e) S) : 5∈S ∨ 7∈S := by
  classical
  by_contra! absent
  have ax : 0<a := by omega
  have ex : 0<e := by omega
  have below := near_product ax ex pr bal absent.1 absent.2
  have above := far_product ax pr bal
  have nearpos : 0≤∏p∈near S,(1+gain p) := by
    apply prod_nonneg
    intro p hp
    have pm : p∈S := (mem_filter.mp (mem_filter.mp hp).1).1
    have pp : (1:ℚ)≤p := by exact_mod_cast (pr p pm).1.one_le
    have gg : 0≤gain p := div_nonneg (by norm_num) (sub_nonneg.mpr pp)
    linarith
  have bound := mul_le_mul above below nearpos (by norm_num : (0:ℚ)≤128/127)
  rw [prod_sdiff (show near S⊆terminal S from filter_subset _ _)] at bound
  have full := (product_to_terminals ax pr bal).trans bound
  have real := Rat.cast_le (K:=ℝ) |>.mpr full
  push_cast at real
  have rf : (∏p∈S,factor p) ≤ (128/127:ℝ)*(19/10) := by simpa [factor] using real
  have eq := joint_identity ax ex pr bal
  have two : (32:ℝ)≤2^a := by
    rw [show (32:ℝ)=2^5 by norm_num]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) ha)
  have three : (81:ℝ)≤3^e := by
    rw [show (81:ℝ)=3^4 by norm_num]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3) he)
  have aup : 1+1/(2:ℝ)^a ≤ 1+1/32 := by linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<32) two]
  have eup : 1+1/(3:ℝ)^e ≤ 1+1/81 := by linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<81) three]
  have prodpos : (0:ℝ)≤∏p∈S,factor p := prod_nonneg (fun p m=>(factor_pos (pr p m).1.pos).le)
  have ab := mul_le_mul aup rf prodpos (by norm_num)
  have all := mul_le_mul eup ab (mul_nonneg (by positivity) prodpos) (by norm_num)
  rw [←eq] at all
  norm_num at all

theorem small_three_five_or_seven {a e : ℕ} {S : Finset ℕ} (he : e=2 ∨ e=3)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*3^e) (bal : Balanced a (3^e) S) : 5∈S ∨ 7∈S := by
  classical
  have supply (h : 0<e) : FixedCore.supply (3^e) ∅ = 1+3^e := by
    simp [FixedCore.supply, FixedCore.sigma, Nat.primeFactors_prime_pow h.ne' Nat.prime_three,
      Nat.prime_three.factorization_pow]
  rcases he with rfl|rfl
  · apply Or.inl
    apply FixedCore.forced (F:=∅) ((by decide : Odd 3).pow) bal pr (empty_subset _) (by decide)
      (by decide) (by decide)
    rw [supply (by decide)];decide
  · apply Or.inr
    apply FixedCore.forced (F:=∅) ((by decide : Odd 3).pow) bal pr (empty_subset _) (by decide)
      (by decide) (by decide)
    rw [supply (by decide)];decide

end ThreeTail

namespace ThreeTail

open Finset FixedTail

theorem simple_card_le_binary {a e : ℕ} {S : Finset ℕ} (ha : 0<a) (he : 0<e)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*3^e) (bal : Balanced a (3^e) S) :
    S.card ≤ a := by
  have oddS (p : ℕ) (hp : p∈S) : Odd p := by
    apply (pr _ hp).1.odd_of_ne_two
    rintro rfl
    exact (pr _ hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
  have oddC : Odd ((3:ℕ)^e) := (by decide : Odd 3).pow
  have db : 2 ∣ FixedCore.sigma (3^e) := by
    have ev : 2 ∣ 1+(3:ℕ)^e := by obtain ⟨k,h⟩ := oddC; exact ⟨k+1,by omega⟩
    simpa [FixedCore.sigma,Nat.primeFactors_prime_pow he.ne' Nat.prime_three,
      Nat.prime_three.factorization_pow] using ev
  have ds : 2^S.card ∣ ∏ p∈S,(1+p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    obtain ⟨k,h⟩ := oddS p hp
    exact ⟨k+1,by omega⟩
  have both := (Nat.mul_dvd_mul db ds).trans (FixedCore.supply_dvd oddC bal (Finset.Subset.refl S))
  have cancel : 2*2^S.card ∣ 2*(2^a*(3^e*(∏ p∈S,p))) := by simpa only [mul_assoc] using both
  have reduced := (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp cancel
  have cop : Nat.Coprime 2 (3^e*(∏ p∈S,p)) :=
    (Nat.coprime_two_left.mpr oddC).mul_right
      (Nat.coprime_prod_right_iff.mpr (fun p hp => Nat.coprime_two_left.mpr (oddS p hp)))
  have d := (cop.pow_left S.card).dvd_of_dvd_mul_right reduced
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_dvd (by positivity) d)

end ThreeTail

namespace ThreeTail

open Finset

def sevenBranchTable : Finset (ℕ×ℕ) :=
  ((range 28) ×ˢ (range 28)).filter fun z =>
    5 < tableDen z - 1 ∧ tableDen z - 1 ≠ 11 ∧ tableDen z - 1 ≠ 17 ∧
    ∀ d ∈ tableSieve, d ∣ tableDen z - 1 → tableDen z - 1 = d

theorem seven_table_mem {p i j : ℕ} (hi : i≤27) (hj : j≤27) (pp : p.Prime)
    (lo : 5<p) (n11 : p≠11) (n17 : p≠17) (eq : 1+p=2^i*3^j) :
    (i,j)∈sevenBranchTable := by
  have v : tableDen (i,j)-1=p := by change 2^i*3^j-1=p;omega
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,?_⟩
  rw [v];refine ⟨lo,n11,n17,?_⟩
  intro d m div
  have nt : d≠1 := fun h => (by decide : 1∉tableSieve) (h ▸ m)
  exact (((Nat.dvd_prime pp).mp div).resolve_left nt).symm

theorem seven_table_product_le : ∏z∈sevenBranchTable,tableGain z ≤ 19/10 := by
  decide +kernel

end ThreeTail

namespace ThreeTail

open Finset FixedTail

theorem near_without_five_eleven_seventeen {a e : ℕ} {S : Finset ℕ} (ha : 0<a) (he : 0<e)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*3^e) (bal : Balanced a (3^e) S)
    (no5 : 5∉S) (no11 : 11∉S) (no17 : 17∉S) : (∏p∈near S,(1+gain p)) ≤ 19/10 := by
  classical
  let D := near S
  have tsub : D⊆terminal S := filter_subset _ _
  let pair (p : ℕ) := if hp:p∈D then
      ((smooth_spec ha pr bal (tsub hp)).choose,(smooth_spec ha pr bal (tsub hp)).choose_spec.choose)
    else (0,0)
  have shape (p : ℕ) (hp : p∈D) : 1+p=2^(pair p).1*3^(pair p).2 := by
    simpa [pair,hp] using (smooth_spec ha pr bal (tsub hp)).choose_spec.choose_spec
  have inject : Set.InjOn pair D := by
    intro p hp q hq eq
    have h := shape p hp
    rw [eq,←shape q hq] at h
    omega
  have embed (p : ℕ) (hp : p∈D) : pair p∈sevenBranchTable := by
    have sp := shape p hp
    have lim := (mem_filter.mp hp).2
    have ps : p∈S := (mem_filter.mp (tsub hp)).1
    have v := pr _ ps
    have low : 5<p := by
      by_contra! h
      have p2 : p≠2 := by rintro rfl;exact v.2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
      have p3 : p≠3 := by rintro rfl;exact v.2 (dvd_mul_of_dvd_right (dvd_pow_self 3 he.ne') _)
      have p5 : p≠5 := fun eq => no5 (eq ▸ ps)
      have menu : ∀k:Fin 6,k.val.Prime → k.val=2 ∨ k.val=3 ∨ k.val=5 := by decide
      have use := menu ⟨p,by omega⟩ v.1
      exact use.elim p2 (fun a=>a.elim p3 p5)
    have cap (x : ℕ) (h : 2^x≤1+p) : x≤27 := by
      by_contra! large
      have big : 2^28≤2^x := Nat.pow_le_pow_right (by decide) large
      norm_num at lim big;omega
    have i := cap (pair p).1 (by rw [sp];exact Nat.le_mul_of_pos_right _ (by positivity))
    have j := cap (pair p).2 (by
      rw [sp]
      exact (Nat.pow_le_pow_left (by decide : 2≤3) _).trans (Nat.le_mul_of_pos_left _ (by positivity)))
    exact seven_table_mem i j v.1 low (fun h=>no11 (h ▸ ps)) (fun h=>no17 (h ▸ ps)) sp
  have image_sub : D.image pair ⊆ sevenBranchTable := by
    rintro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact embed p hp
  have weights (p : ℕ) (hp : p∈D) : (1+gain p)=tableGain (pair p) := by
    have z := shape p hp
    unfold tableGain gain
    rw [←z]
    push_cast
    ring
  have table_gain_one_le (z : ℕ×ℕ) (m : z∈sevenBranchTable) : (1:ℚ) ≤ tableGain z := by
    have big := (mem_filter.mp m).2.1
    have n : 2≤tableDen z := by omega
    have rr : (2:ℚ)≤tableDen z := by exact_mod_cast n
    change (1:ℚ) ≤ 1 + 2/((tableDen z:ℚ)-2)
    linarith [div_nonneg (by norm_num : (0:ℚ)≤2) (sub_nonneg.mpr rr)]
  calc
    _ = ∏z∈D.image pair,tableGain z := by rw [prod_image inject];exact prod_congr rfl weights
    _ ≤ ∏z∈sevenBranchTable,tableGain z := by
      apply prod_le_prod_of_subset_of_one_le image_sub
      · intro z m
        exact (zero_le_one.trans (table_gain_one_le z (image_sub m)))
      · intro z m _; exact table_gain_one_le z m
    _ ≤ _ := seven_table_product_le

end ThreeTail

namespace ThreeTail

open Finset FixedTail

theorem near_above_when {a e A E : ℕ} {S : Finset ℕ} (ax : 0<a) (ex : 0<e)
    (ha : A≤a) (he : E≤e)
    (numerical : (1+1/(3:ℝ)^E)*((1+1/(2:ℝ)^A)*((128/127:ℝ)*(19/10)))<2)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*3^e) (bal : Balanced a (3^e) S) :
    (19/10:ℚ)<∏p∈near S,(1+gain p) := by
  classical
  by_contra! below
  have above := far_product ax pr bal
  have nearpos : 0≤∏p∈near S,(1+gain p) := by
    apply prod_nonneg
    intro p hp
    have pm : p∈S := (mem_filter.mp (mem_filter.mp hp).1).1
    have pp : (1:ℚ)≤p := by exact_mod_cast (pr p pm).1.one_le
    have gg : 0≤gain p := div_nonneg (by norm_num) (sub_nonneg.mpr pp)
    linarith
  have bound := mul_le_mul above below nearpos (by norm_num : (0:ℚ)≤128/127)
  rw [prod_sdiff (show near S⊆terminal S from filter_subset _ _)] at bound
  have full := (product_to_terminals ax pr bal).trans bound
  have real := Rat.cast_le (K:=ℝ) |>.mpr full
  push_cast at real
  have rf : (∏p∈S,factor p) ≤ (128/127:ℝ)*(19/10) := by simpa [factor] using real
  have eq := joint_identity ax ex pr bal
  have aup : 1+1/(2:ℝ)^a≤1+1/(2:ℝ)^A := by
    linarith [one_div_le_one_div_of_le (by positivity : (0:ℝ)<2^A) (pow_le_pow_right₀ (by norm_num) ha)]
  have eup : 1+1/(3:ℝ)^e≤1+1/(3:ℝ)^E := by
    linarith [one_div_le_one_div_of_le (by positivity : (0:ℝ)<3^E) (pow_le_pow_right₀ (by norm_num) he)]
  have prodpos : (0:ℝ)≤∏p∈S,factor p := prod_nonneg (fun p m=>(factor_pos (pr p m).1.pos).le)
  have ab := mul_le_mul aup rf prodpos (by positivity)
  have all := mul_le_mul eup ab (mul_nonneg (by positivity) prodpos) (by positivity)
  rw [←eq] at all
  exact numerical.not_ge all

theorem seven_branch_support {a e : ℕ} {S : Finset ℕ} (ha : 5≤a) (he : 4≤e)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*3^e) (bal : Balanced a (3^e) S)
    (no5 : 5∉S) : 7∈S ∧ (11∈S ∨ 17∈S) := by
  refine ⟨(large_five_or_seven ha he pr bal).resolve_left no5,?_⟩
  by_contra! absent
  have cap := near_without_five_eleven_seventeen (by omega : 0<a) (by omega : 0<e)
    pr bal no5 absent.1 absent.2
  exact (not_lt_of_ge cap) (near_above_when (by omega) (by omega) ha he (by norm_num) pr bal)

end ThreeTail

namespace ThreeTail

open Finset FixedTail

theorem small_binary_five {a e : ℕ} {S : Finset ℕ} (ha : 0<a) (small : a≤4) (he : 3≤e)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*3^e) (bal : Balanced a (3^e) S) :
    5∈S := by
  by_contra! absent
  have e0 : 0<e := by omega
  have c := simple_card_le_binary ha e0 pr bal
  have large (p : ℕ) (hp : p∈S) : 7≤p := by
    have prime := (pr p hp).1
    have p2 : p≠2 := by
      rintro rfl
      exact (pr _ hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
    have p3 : p≠3 := by
      rintro rfl
      exact (pr _ hp).2 (dvd_mul_of_dvd_right (dvd_pow_self 3 e0.ne') _)
    have p5 : p≠5 := fun h => absent (h ▸ hp)
    by_contra! low
    interval_cases p <;> contradiction
  have term (p : ℕ) (hp : p∈S) : factor p ≤ 8/7 := by
    have lo : (7:ℝ)≤p := by exact_mod_cast large p hp
    rw [factor,div_le_iff₀ (by linarith : (0:ℝ)<p)]
    linarith
  have prod : (∏ p∈S,factor p) ≤ (8/7:ℝ)^a := calc
    _ ≤ ∏ p∈S, (8/7:ℝ) := Finset.prod_le_prod
      (fun p hp => (factor_pos (pr _ hp).1.pos).le) term
    _ = _ := Finset.prod_const _
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) c
  have u : (1:ℝ)+1/(3:ℝ)^e ≤ 28/27 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3^3)
      (pow_le_pow_right₀ (by norm_num : 1≤(3:ℝ)) he)
    linarith
  have clash : (2:ℝ) ≤ 28/27*((1+1/(2:ℝ)^a)*(8/7)^a) := calc
    _ = _ := joint_identity ha e0 pr bal
    _ ≤ _ := mul_le_mul u (mul_le_mul_of_nonneg_left prod (by positivity))
      (mul_nonneg (by positivity) (Finset.prod_nonneg (fun p hp => (factor_pos (pr _ hp).1.pos).le)))
      (by norm_num)
  interval_cases a <;> norm_num at clash

end ThreeTail

namespace ThreeTail

open Finset FixedTail

theorem seven_branch_all {a e : ℕ} {S : Finset ℕ} (ha : 0<a) (he : 2≤e)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*3^e) (bal : Balanced a (3^e) S)
    (no5 : 5∉S) : 7∈S ∧ (11∈S ∨ 17∈S) := by
  classical
  by_cases ee : e=2
  · subst e
    have c5 : 5∈S := by
      apply FixedCore.forced (F:=∅) ((by decide : Odd 3).pow) bal pr (empty_subset _) (by decide)
        (by decide) (by decide)
      decide +kernel
    exact (no5 c5).elim
  have ge : 3≤e := by omega
  by_cases ss : a≤4
  · exact (no5 (small_binary_five ha ss ge pr bal)).elim
  by_cases high : 4≤e
  · exact seven_branch_support (by omega) high pr bal no5
  have e3 : e=3 := by omega
  subst e
  refine ⟨(small_three_five_or_seven (Or.inr rfl) pr bal).resolve_left no5,?_⟩
  by_cases a8 : 8≤a
  · by_contra! absent
    have cap := near_without_five_eleven_seventeen ha (by decide) pr bal no5 absent.1 absent.2
    exact (not_lt_of_ge cap) (near_above_when ha (by decide) a8 (le_refl 3) (by norm_num) pr bal)
  have mini : a=5 ∨ a=6 ∨ a=7 := by omega
  rcases mini with rfl|rfl|rfl
  · left
    apply FixedCore.seeded_subset (g:=33) (k:=1) (by decide) ((by decide : Odd 3).pow)
      (by decide) bal pr
    decide +kernel
  · exfalso;apply no5
    apply FixedCore.seeded_subset (g:=65) (k:=1) (by decide) ((by decide : Odd 3).pow)
      (by decide) bal pr
    decide +kernel
  · left
    apply FixedCore.seeded_subset (g:=129) (k:=2) (by decide) ((by decide : Odd 3).pow)
      (by decide) bal pr
    decide +kernel

end ThreeTail

namespace ThreeTail

open Finset FixedTail

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem actual_three_support {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (u : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) :
    ∃ S : Finset ℕ, 0<n.factorization 2 ∧ 2≤n.factorization 3 ∧
      (∀p∈S,p.Prime ∧ ¬p∣2^(n.factorization 2)*3^(n.factorization 3)) ∧
      Balanced (n.factorization 2) (3^(n.factorization 3)) S ∧ (∀p∈S,p∣n) := by
  classical
  let a := n.factorization 2
  let e := n.factorization 3
  let S := (n.primeFactors.erase 2).filter (fun p=>p∉({3}:Finset ℕ))
  have two := two_dvd_of_isUnitaryPerfect unit
  have ha : 0<a := Nat.prime_two.factorization_pos_of_dvd unit.2.ne' two
  have repeated := ((u 3).mpr rfl).2.2
  have he : 2≤e := (Nat.prime_three.pow_dvd_iff_le_factorization unit.2.ne').mp repeated
  have hm : 3∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    dvd_trans (by decide : 3∣3^2) repeated,unit.2.ne'⟩
  have hs : ∀p∈n.primeFactors, p≠2 → p≠3 → n.factorization p=1 := by
    intro p m p2 p3
    have pp := Nat.prime_of_mem_primeFactors m
    have pos := pp.factorization_pos_of_dvd unit.2.ne' (Nat.dvd_of_mem_primeFactors m)
    have lim : ¬2≤n.factorization p := fun e2=>p3 ((u p).mp ⟨pp,p2,(pp.pow_dvd_iff_le_factorization unit.2.ne').mpr e2⟩)
    omega
  obtain ⟨pr,identity⟩ := kernel_balance_one unit hm (by decide) hs
  have spec (p : ℕ) (m : p∈S) : p.Prime ∧ ¬p∣2^a*3^e := by
    have pp := (pr p m).1
    have p2 := (pr p m).2
    have p3 : p≠3 := fun h=>(mem_filter.mp m).2 (mem_singleton.mpr h)
    refine ⟨pp,?_⟩
    intro d
    rcases pp.dvd_mul.mp d with d2|d3
    · exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow d2))
    · exact p3 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp (pp.dvd_of_dvd_pow d3))
  have bal : Balanced a (3^e) S := by
    change FixedCore.Balanced (3^e) a S
    unfold FixedCore.Balanced
    rw [show FixedCore.sigma (2^a*3^e)=(2^a+1)*FixedCore.sigma (3^e) from
      Borrowed.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1.sigma_power_two_times ha ((by decide : Odd 3).pow)]
    have eq3 : FixedCore.sigma (3^e)=1+3^e := by
      simp [FixedCore.sigma, Nat.primeFactors_prime_pow (by omega : e≠0) Nat.prime_three,
        Nat.prime_three.factorization_pow]
    rw [eq3]
    change (2^a+1)*(1+3^e)*(∏p∈S,(p+1)) = 2^(a+1)*3^e*(∏p∈S,p) at identity
    simpa only [Nat.pow_succ, Nat.add_comm 1, mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using identity
  have divides (p) (m : p∈S) : p∣n :=
    Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp m).1)
  exact ⟨S,ha,he,spec,bal,divides⟩

theorem unitary_without_five {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (u : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (no5 : ¬5∣n) :
    7∣n ∧ (11∣n ∨ 17∣n) := by
  obtain ⟨S,ha,he,pr,bal,divides⟩ := actual_three_support unit u
  have h := seven_branch_all ha he pr bal (fun mem=>no5 (divides 5 mem))
  exact ⟨divides 7 h.1,h.2.imp (divides 11) (divides 17)⟩

end ThreeTail

end FiveSevenSupport

/-- If 3 is the only repeated odd prime factor of a unitary-perfect number, either
5 divides it, or both 7 and at least one of 11 and 17 divide it. -/
theorem Erdos1052.five_or_seven_and_eleven_or_seventeen {n : ℕ}
    (unitary : Erdos1052.IsUnitaryPerfect n)
    (sole : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) :
    5 ∣ n ∨ (7 ∣ n ∧ (11 ∣ n ∨ 17 ∣ n)) := by
  by_cases five : 5 ∣ n
  · exact Or.inl five
  · exact Or.inr (FiveSevenSupport.ThreeTail.unitary_without_five unitary sole five)

#print axioms Erdos1052.five_or_seven_and_eleven_or_seventeen
