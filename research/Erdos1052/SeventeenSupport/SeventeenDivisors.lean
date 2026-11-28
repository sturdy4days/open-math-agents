import SeventeenExponent

/-! A divisor of a Fermat-type factor need not itself be prime to force
a second contribution to the exhausted three-adic budget. -/
namespace PrimeCore
open Finset CoreTwoFive

private theorem list_two {s : List ℕ} (h : s.prod%3=2) : ∃ p∈s,p%3=2 := by
  induction s with
  | nil => contradiction
  | cons x s ih =>
    by_cases d : x%3=2
    · exact ⟨x,List.mem_cons_self,d⟩
    have m : s.prod%3=2 := by
      rw [List.prod_cons,Nat.mul_mod] at h
      have ax : x%3=0 ∨ x%3=1 := by omega
      by_contra ne
      have bs : s.prod%3=0 ∨ s.prod%3=1 := by omega
      rcases ax with aa|aa <;> rcases bs with bb|bb <;> simp [aa,bb] at h
    obtain ⟨p,mem,res⟩ := ih m
    exact ⟨p,List.mem_cons_of_mem _ mem,res⟩

private theorem eleven_no_square_succ (x : ℕ) : ¬11∣x*x+1 := by
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod]
  generalize hx : x%11=y
  have lt : y<11 := hx ▸ Nat.mod_lt _ (by decide)
  interval_cases y <;> decide

private theorem odd_lift {x k f : ℕ} (res : f % (2*k)=k) : x^k+1 ∣ x^f+1 := by
  obtain ⟨j,rfl⟩ : ∃ j, f=k*(2*j+1) := ⟨f/(2*k), by
    have h := Nat.div_add_mod f (2*k)
    rw [res] at h
    linarith⟩
  have d := Odd.nat_add_dvd_pow_add_pow (x^k) 1 (n:=2*j+1) ⟨j,rfl⟩
  simpa [←pow_mul] using d

private theorem no_second {a f r : ℕ} {S : Finset ℕ} (h : Kernel a 17 f S)
    (elev : 11∈S) (m : r∈S) (ne : r≠11) (res : r%3=2) : False := by
  have v := spend_member (q:=3) (mem_erase.mpr ⟨ne,m⟩ : r∈S.erase 11)
  have t := add_sum_erase S (fun p => val 3 (p+1)) elev
  change val 3 (11+1) + spend 3 (S.erase 11) = spend 3 S at t
  have one : val 3 (11+1)=1 := by decide +kernel
  have b : 0<val 3 (r+1) := Nat.prime_three.factorization_pos_of_dvd (by omega) (by omega)
  have ledger := ledger_three h
  omega

theorem forbidden_exponent {a f k z : ℕ} {S : Finset ℕ} (h : Kernel a 17 f S)
    (elev : 11∈S) (odd : Odd z) (res : z%3=2) (fac : z∣17^k+1) : f%(2*k)≠k := by
  intro hit
  have zn : z≠0 := by omega
  have prod : z.primeFactorsList.prod%3=2 := by rwa [Nat.prod_primeFactorsList zn]
  obtain ⟨p,mp,r3⟩ := list_two prod
  have pr := Nat.prime_of_mem_primeFactorsList mp
  have dz := Nat.dvd_of_mem_primeFactorsList mp
  have dv : p∣17^f+1 := dz.trans (fac.trans (odd_lift hit))
  have n2 : p≠2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr dz)
  have v : 0<val p (17^f+1) := pr.factorization_pos_of_dvd (by positivity) dv
  have n5 : p≠5 := by rintro rfl; have fac5 := ledger_five h; omega
  have big : 5<p := by omega
  have ef := (seventeen_residues h elev).2
  have n11 : p≠11 := by
    rintro rfl
    obtain ⟨u,hu⟩ : Even f := Nat.even_iff.mpr (by omega)
    rw [hu,pow_add] at dv
    exact eleven_no_square_succ _ dv
  have n17 : p≠17 := by
    rintro rfl
    by_cases fz : f=0
    · simp [fz] at dv
    · have d : 17∣17^f := dvd_pow_self _ fz
      have one := Nat.dvd_sub dv d
      simp at one
  have m : p∈S := by
    by_contra no
    have e := ledger_ordinary h big n17
    rw [if_neg no] at e
    omega
  exact no_second h elev m n11 r3

theorem seventeen_exponent_512 {a f : ℕ} {S : Finset ℕ} (h : Kernel a 17 f S)
    (elev : 11∈S) : 512∣f := by
  have lower := seventeen_exponent_256 h elev
  have cut := forbidden_exponent (k:=256) (z:=416420137483480695801857) h elev
    (by decide) (by decide) (by decide +kernel)
  omega

theorem later_exclusions {a f : ℕ} {S : Finset ℕ} (h : Kernel a 17 f S)
    (elev : 11∈S) : f%4096≠2048 ∧ f%8192≠4096 ∧ f%16384≠8192 := by
  exact ⟨forbidden_exponent (k:=2048) (z:=52556480513) h elev (by decide) (by decide) (by decide +kernel),
    forbidden_exponent (k:=4096) (z:=4169729) h elev (by decide) (by decide) (by decide +kernel),
    forbidden_exponent (k:=8192) (z:=65537) h elev (by decide) (by decide) (by decide +kernel)⟩

#print axioms seventeen_exponent_512
#print axioms later_exclusions
end PrimeCore
