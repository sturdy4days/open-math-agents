import proofs.«oeis-a143138»
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree

/-!
# Explicit starting indices for A143138

For every squarefree modulus k>1, the first row fails the totient-period
congruence, and every row from n=2 onward satisfies it. The initial failure
is exactly one modulo k. For any positive modulus k, the totient-period
congruence holds from max(2, max_{p|k} p^(v_p(k)-1)).

Proof details and replay instructions accompany this file in Onsets.md.
-/

namespace BalaStirling

/-- A common bound for prime-power starting indices, with two allowed
to handle a separate initial term of the sequence. -/
def primePowerOnset (k : ℕ) : ℕ :=
  max 2 (k.primeFactors.sup fun p => p^(k.factorization p-1))

private theorem totient_period_with_bound (f : ℕ → ℕ)
    (hp : ∀ p a : ℕ, p.Prime → 0<a →
      ∀ n≥p^(a-1), f (n+(p^a).totient) ≡ f n [MOD p^a]) (N : ℕ) :
    ∀ k : ℕ, 0<k →
      (∀ p a : ℕ, p.Prime → 0<a → p^a∣k → p^(a-1)≤N) →
      ∀ n≥N, f (n+k.totient) ≡ f n [MOD k] := by
  apply Nat.recOnPosPrimePosCoprime
  · intro p a prime pos _ bound n hn
    exact hp p a prime pos n ((bound p a prime pos (dvd_refl _)).trans hn)
  · omega
  · exact fun _ _ _ _ => Nat.modEq_one
  · intro a b ha hb cop ia ib _ bound n hn
    have ha' := ia (by omega) (fun p e pp he hd =>
      bound p e pp he (hd.trans (dvd_mul_right a b)))
    have hb' := ib (by omega) (fun p e pp he hd =>
      bound p e pp he (hd.trans (dvd_mul_left b a)))
    obtain ⟨u,hu⟩ := Nat.totient_dvd_of_dvd (dvd_mul_right a b)
    obtain ⟨v,hv⟩ := Nat.totient_dvd_of_dvd (dvd_mul_left b a)
    apply (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
    constructor
    · rw [hu]
      exact eventually_period_multiple ha' u n hn
    · rw [hv]
      exact eventually_period_multiple hb' v n hn

/-- Explicit start for Euler-period congruences at an arbitrary modulus.
Each prime power dividing k contributes the start for its own congruence. -/
theorem period_from_prime_power_onsets (f : ℕ → ℕ)
    (hp : ∀ p a : ℕ, p.Prime → 0<a →
      ∀ n≥p^(a-1), f (n+(p^a).totient) ≡ f n [MOD p^a])
    {k n : ℕ} (hk : 0<k) (hn : primePowerOnset k≤n) :
    f (n+k.totient) ≡ f n [MOD k] := by
  apply totient_period_with_bound f hp (primePowerOnset k) k hk _ n hn
  intro p a pp ha hd
  have ea := (pp.pow_dvd_iff_le_factorization hk.ne').mp hd
  have mem : p ∈ k.primeFactors := Nat.mem_primeFactors.mpr
    ⟨pp,(dvd_pow_self p ha.ne').trans hd,hk.ne'⟩
  calc
    p^(a-1) ≤ p^(k.factorization p-1) :=
      Nat.pow_le_pow_right pp.pos (by omega)
    _ ≤ k.primeFactors.sup (fun q => q^(k.factorization q-1)) := Finset.le_sup (f := fun q => q^(k.factorization q-1)) mem
    _ ≤ _ := Nat.le_max_right _ _

end BalaStirling

namespace BalaStirling

/-- A common starting index for Euler periods at all primes also works
at every squarefree modulus. -/
theorem squarefree_period_from_primes (f : ℕ → ℕ)
    (hp : ∀ p : ℕ, p.Prime → ∀ n≥1, f (n+p.totient) ≡ f n [MOD p]) :
    ∀ k : ℕ, Squarefree k → ∀ n≥1, f (n+k.totient) ≡ f n [MOD k] := by
  apply Nat.recOnPosPrimePosCoprime
  · intro p e prime pos sq
    have he := (Nat.squarefree_pow_iff prime.ne_one pos.ne').mp sq
    rw [he.2,pow_one]
    exact hp p prime
  · intro sq
    exact (not_squarefree_zero sq).elim
  · exact fun _ _ _ => Nat.modEq_one
  · intro a b _ _ cop ia ib sq n hn
    have ha := ia (sq.squarefree_of_dvd (dvd_mul_right a b))
    have hb := ib (sq.squarefree_of_dvd (dvd_mul_left b a))
    obtain ⟨u,hu⟩ := Nat.totient_dvd_of_dvd (dvd_mul_right a b)
    obtain ⟨v,hv⟩ := Nat.totient_dvd_of_dvd (dvd_mul_left b a)
    apply (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
    constructor
    · rw [hu]
      exact eventually_period_multiple ha u n hn
    · rw [hv]
      exact eventually_period_multiple hb v n hn

end BalaStirling

namespace BalaOnset

open Finset

/-- Positive columns have no exceptional term at the first index. -/
def term (n j : ℕ) := if j = 0 then 0 else
  ((2*j).factorial/j.factorial)*Nat.stirlingSecond (n-1+j) (2*j)

def positiveSequence (n : ℕ) := ∑ j ∈ range n, term n j

theorem weighted_at {p a j h : ℕ} (hp : p.Prime) (ha : 0<a) (past : p^(a-1)≤h) :
    ((2*j).factorial/j.factorial)*Nat.stirlingSecond (h+(p^a).totient) (2*j) ≡
    ((2*j).factorial/j.factorial)*Nat.stirlingSecond h (2*j) [MOD p^a] := by
  let w := (2*j).factorial / j.factorial
  by_cases large : p^a ≤ 2*j
  · have div : p^a ∣ w := BalaStirling.dvd_factorial_ratio (pow_pos hp.pos _) large
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left div _)).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left div _)).symm
  · let b := Nat.log p (2*j)
    let t := a - 1 - b
    have small : b < a := Nat.log_lt_of_lt_pow' ha.ne' (by omega)
    have split : b+(t+1)=a := by dsimp [t]; omega
    have decomp : (p^a).totient = (p-1)*p^b*p^t := by
      have ha' : a=(b+t)+1 := by omega
      rw [ha',Nat.totient_prime_pow_succ hp,pow_add]
      ring
    have block := StirlingPeriod.block_power p (2*j) b hp (Nat.lt_pow_succ_log_self hp.one_lt _)
    have wd : p^b ∣ w := by
      by_cases zj : j=0
      · subst j; simp [b,w]
      · exact BalaStirling.dvd_factorial_ratio (pow_pos hp.pos _)
          (Nat.pow_log_le_self p (by omega : 2*j ≠ 0))
    have past' : p^b*p^t≤h := by rwa [←pow_add,show b+t=a-1 by omega]
    have col := StirlingPeriod.column_shift hp past' block
    rw [decomp]
    apply (col.mul_left' w).of_dvd
    conv_lhs => rw [←split,pow_add]
    exact Nat.mul_dvd_mul wd (dvd_refl _)

/-- The upper cutoff in the positive-column sum can be fixed even for early
rows. Missing large columns vanish above the diagonal of the Stirling array. -/
theorem positive_fixed {k n : ℕ} (hk : 0<k) (hn : 0<n) :
    positiveSequence n ≡ ∑ j ∈ range k, term n j [MOD k] := by
  unfold positiveSequence
  by_cases le : n≤k
  · suffices eq : (∑ j ∈ range n, term n j) = ∑ j ∈ range k, term n j by rw [eq]
    apply Finset.sum_subset (Finset.range_mono le)
    intro j _ hj
    have jn : n≤j := by simpa using hj
    have zero := Nat.stirlingSecond_eq_zero_of_lt (show n-1+j<2*j by omega)
    simp [term,zero]
  · have trim : ∀ r≥k, (∑ j ∈ range r, term n j) ≡ ∑ j ∈ range k, term n j [MOD k] := by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base => rfl
      | succ r hr ih =>
        have z : term n r ≡ 0 [MOD k] := by
          rw [term,if_neg (by omega : r≠0),Nat.modEq_zero_iff_dvd]
          exact dvd_mul_of_dvd_left (BalaStirling.factorial_ratio_tail hk hr) _
        rw [sum_range_succ]
        simpa only [Nat.add_zero] using ih.add z
    exact trim n (by omega)

theorem positive_prime_power {p a : ℕ} (hp : p.Prime) (ha : 0<a) :
    ∀ n≥p^(a-1), positiveSequence (n+(p^a).totient) ≡ positiveSequence n [MOD p^a] := by
  intro n hn
  have pos := pow_pos hp.pos (a-1)
  have posK := pow_pos hp.pos a
  have npos : 0<n := by omega
  apply (positive_fixed posK (by omega)).trans
  apply Nat.ModEq.trans _ (positive_fixed posK npos).symm
  apply Nat.ModEq.sum
  intro j _
  by_cases jz : j=0
  · simp only [term,jz]; rfl
  · simp only [term,if_neg jz]
    rw [show n+(p^a).totient-1+j = n-1+j+(p^a).totient by omega]
    exact weighted_at hp ha (by omega)

theorem sequence_eq_positive {n : ℕ} (hn : 2≤n) :
    OMA.S_oeis_a143138.sequence n = positiveSequence n := by
  unfold OMA.S_oeis_a143138.sequence positiveSequence
  apply Finset.sum_congr rfl
  intro j _
  by_cases jz : j=0
  · subst j
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (show n-1≠0 by omega)
    simp [term,ht]
  · simp [term,jz]

theorem sequence_one : OMA.S_oeis_a143138.sequence 1 = 1 := by
  simp [OMA.S_oeis_a143138.sequence]

theorem positive_one : positiveSequence 1 = 0 := by simp [positiveSequence,term]

end BalaOnset

namespace BalaOnset

theorem positive_squarefree {k : ℕ} (sq : Squarefree k) :
    ∀ n≥1, positiveSequence (n+k.totient) ≡ positiveSequence n [MOD k] := by
  apply BalaStirling.squarefree_period_from_primes _ _ k sq
  intro p hp
  simpa using (positive_prime_power (a:=1) hp (by decide))

theorem squarefree_from_two {k : ℕ} (sq : Squarefree k) :
    ∀ n≥2, OMA.S_oeis_a143138.sequence (n+k.totient) ≡
      OMA.S_oeis_a143138.sequence n [MOD k] := by
  intro n hn
  rw [sequence_eq_positive (by omega),sequence_eq_positive hn]
  exact positive_squarefree sq n (by omega)

/-- At the first positive row, the next value in the same totient progression
is zero modulo k. That first row itself is one. -/
theorem squarefree_first_defect {k : ℕ} (sq : Squarefree k) :
    OMA.S_oeis_a143138.sequence (1+k.totient) ≡ 0 [MOD k] := by
  have hk : 0<k := Nat.pos_of_ne_zero (fun h => not_squarefree_zero (h ▸ sq))
  have t := Nat.totient_pos.mpr hk
  rw [sequence_eq_positive (by omega),←positive_one]
  exact positive_squarefree sq 1 (by decide)

/-- Exact criterion on the proposed starting row of Euler's totient period. -/
theorem squarefree_threshold_iff {k N : ℕ} (sq : Squarefree k) (nk : 1<k) :
    (∀ n≥N, OMA.S_oeis_a143138.sequence (n+k.totient) ≡
      OMA.S_oeis_a143138.sequence n [MOD k]) ↔ 2≤N := by
  constructor
  · intro all
    by_contra! small
    have wrong := (squarefree_first_defect sq).symm.trans (all 1 (by omega))
    rw [sequence_one] at wrong
    change 0%k = 1%k at wrong
    rw [Nat.zero_mod,Nat.mod_eq_of_lt nk] at wrong
    contradiction
  · intro hn n le
    exact squarefree_from_two sq n (by omega)

/-- Every prime divisor of an arbitrary modulus divides the first shifted row. -/
theorem prime_first_defect {p k : ℕ} (hp : p.Prime) (hk : 0<k) (pk : p∣k) :
    p ∣ OMA.S_oeis_a143138.sequence (1+k.totient) := by
  have pos := Nat.totient_pos.mpr hk
  rw [sequence_eq_positive (by omega), ← Nat.modEq_zero_iff_dvd, ← positive_one]
  obtain ⟨s,hs⟩ := Nat.totient_dvd_of_dvd pk
  rw [hs]
  apply BalaStirling.eventually_period_multiple _ s 1 (by decide : 1≤1)
  exact positive_squarefree hp.squarefree

/-- The first positive row fails the totient shift for every modulus above one. -/
theorem first_row_fails {k : ℕ} (hk : 1<k) :
    ¬ OMA.S_oeis_a143138.sequence (1+k.totient) ≡ OMA.S_oeis_a143138.sequence 1 [MOD k] := by
  intro eq
  let p := k.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have pk : p ∣ k := Nat.minFac_dvd k
  have bad := (Nat.modEq_zero_iff_dvd.mpr (prime_first_defect hp (by omega) pk)).symm.trans (eq.of_dvd pk)
  rw [sequence_one] at bad
  change 0%p = 1%p at bad
  rw [Nat.zero_mod,Nat.mod_eq_of_lt hp.one_lt] at bad
  contradiction

end BalaOnset

namespace BalaOnset

theorem explicit_onset {k n : ℕ} (hk : 0<k) (hn : BalaStirling.primePowerOnset k ≤ n) :
    OMA.S_oeis_a143138.sequence (n+k.totient) ≡ OMA.S_oeis_a143138.sequence n [MOD k] := by
  have h2 := (Nat.le_max_left 2 _).trans hn
  rw [sequence_eq_positive (by omega),sequence_eq_positive h2]
  exact BalaStirling.period_from_prime_power_onsets positiveSequence
    (fun _ _ hp ha => positive_prime_power hp ha) hk hn

end BalaOnset
