import PrimitiveFactor
import SeedGcd
import AtlasRegistered

/-! Arbitrarily rough semiprime odd parts that the squarefree seed excludes. -/

namespace BinarySeed
open PrimeCore

theorem divisor_pair_forbidden {a f l r : ℕ} {S : Finset ℕ} (h : Kernel a 17 f S)
    (hf : 2≤f) (hl : l.Prime) (hl2 : 2<l) (hr : r.Prime)
    (factor : r∣16^l+1) (dl : l∣a) : ¬r∣a := by
  intro dr
  have rem := (seventeen_residues h (PrimeAtlas.seventeen_eleven h hf)).1
  have d4 : 4∣a := by omega
  have lodd := hl.odd_iff.mpr (by omega)
  have co : Nat.Coprime 4 l := by simpa using lodd.coprime_two_left.pow_left 2
  obtain ⟨t,ht⟩ := co.mul_dvd_of_dvd_of_dvd d4 dl
  have ot : Odd t := by
    apply Nat.odd_iff.mpr
    rcases Nat.mod_two_eq_zero_or_one t with he|he
    · have dt : 2∣t := Nat.dvd_of_mod_eq_zero he
      obtain ⟨s,hs⟩ := dt
      have da : 8∣a := ⟨l*s, by rw [ht,hs]; ring⟩
      omega
    · exact he
  have hdiv := Odd.nat_add_dvd_pow_add_pow (16^l) 1 ot
  rw [one_pow,←pow_mul] at hdiv
  have pe : (16:ℕ)^(l*t)=2^a := by
    rw [show (16:ℕ) = 2^4 by decide,←pow_mul,ht,Nat.mul_assoc]
  rw [pe] at hdiv
  have dseed := factor.trans hdiv
  have cp := (seed_coprimalities h hf).1
  exact hr.not_dvd_one (by simpa [cp.gcd_eq_one] using Nat.dvd_gcd dr dseed)

theorem registered_incompatible_primes {l : ℕ} (hl : l.Prime) (large : 17<l) :
    ∃r, r.Prime ∧ l<r ∧ r∣16^l+1 ∧ ∀ a f : ℕ, 2≤f →
      a∈exponents (9*17^f) → l∣a → ¬r∣a := by
  obtain ⟨r,hr,big,factor⟩ := large_prime_of_prime_succ (b:=16) (by decide) (by decide) hl large
  refine ⟨r,hr,big,factor,?_⟩
  intro a f hf mem
  obtain ⟨S,h⟩ := kernel_of_registered (by decide : Nat.Prime 17) (by decide) hf mem
  exact divisor_pair_forbidden h hf hl (by omega) hr factor

theorem excluded_beyond_every_cutoff (B : ℕ) :
    ∃ l r : ℕ, l.Prime ∧ r.Prime ∧ B<l ∧ l<r ∧ (4*l*r)%8=4 ∧
      (∀ p : ℕ, p.Prime → p≠2 → p ∣ 4*l*r → B<p) ∧
      ∀ f : ℕ, 2≤f → 4*l*r ∉ exponents (9*17^f) := by
  obtain ⟨l,hle,hl⟩ := Nat.exists_infinite_primes (B+18)
  obtain ⟨r,hr,hlr,_,inc⟩ := registered_incompatible_primes hl (by omega)
  have ol := hl.odd_iff.mpr (by omega)
  have ro := hr.odd_iff.mpr (by omega)
  have orr := Nat.odd_iff.mp (ol.mul ro)
  refine ⟨l,r,hl,hr,by omega,hlr,?_,?_,?_⟩
  · rw [Nat.mul_assoc]
    omega
  · intro p pr p2 div
    rcases pr.dvd_mul.mp div with d|d
    · rcases pr.dvd_mul.mp d with d|d
      · have := pr.dvd_of_dvd_pow (n:=2) (show p ∣ 2^2 from d)
        exact False.elim (p2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp this))
      · have := (Nat.prime_dvd_prime_iff_eq pr hl).mp d
        omega
    · have := (Nat.prime_dvd_prime_iff_eq pr hr).mp d
      omega
  · intro f hf mem
    exact inc _ _ hf mem (dvd_mul_of_dvd_left (dvd_mul_left l 4) r) (dvd_mul_left _ _)

#print axioms registered_incompatible_primes
#print axioms excluded_beyond_every_cutoff
end BinarySeed
