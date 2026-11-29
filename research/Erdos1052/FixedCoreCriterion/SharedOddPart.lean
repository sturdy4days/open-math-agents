import ShiftBudget

/-! Finite capacity in the odd core for a family of repeated odd parts of
shifts. Different odd parts may share prime divisors. The seed and every
chosen shift are charged to the original raw multiplicative identity. -/
namespace RawShiftBudget
open Finset FixedCore TerminalBudget

theorem repeated_terminal {a c s t : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : Odd c) (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*c) (bal : Balanced c a S)
    (hs : s∈S) (ht : t∈S) (ne : s≠t) (same : oddpart s=oddpart t) : Terminal S s := by
  intro q hq qd
  obtain ⟨qp,qout⟩ := pr q hq
  have qtwo : q≠2 := by
    rintro rfl
    exact qout (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
  have qnd : ¬q∣2 := fun d => qtwo ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp d)
  have qo : q∣oddpart s := by
    rw [←shift s] at qd
    exact (qp.dvd_mul.mp qd).resolve_left (fun d=>qnd (qp.dvd_of_dvd_pow d))
  rw [same] at qo
  have qt : q∣1+t := qo.trans (Nat.ordCompl_dvd ..)
  have subset : ({s,t} : Finset ℕ) ⊆ S := by
    intro x hx
    rcases mem_insert.mp hx with eq | xt
    · exact eq ▸ hs
    · simpa [mem_singleton.mp xt] using ht
  have allowance := FixedCore.allowance hc bal pr subset qtwo
  have out : ¬q∣c := fun e=>qout (dvd_mul_of_dvd_right e _)
  rw [if_neg out] at allowance
  have dv : q^2∣supply c {s,t} := by
    simpa [supply, ne, pow_two] using
      dvd_mul_of_dvd_right (Nat.mul_dvd_mul qd qt) (sigma c)
  have nz : supply c {s,t}≠0 := by
    simp [supply,ne,(sigma_pos c).ne']
  have two := (qp.pow_dvd_iff_le_factorization nz).mp dv
  omega

theorem seed_and_terminals {a c : ℕ} {S F : Finset ℕ}
    (ha : 0<a) (hc : Odd c) (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*c) (bal : Balanced c a S)
    (sub : F⊆S) (terminal : ∀p∈F,Terminal S p) :
    Nat.gcd c (sigma (2^a*c)) * ∏p∈F,oddpart p ∣ c := by
  let u := sigma (2^a*c)
  let g := Nat.gcd c u
  let m := ∏p∈F,oddpart p
  have gc : g∣c := Nat.gcd_dvd_left .. 
  have mc : m∣c := terminal_product_dvd ha hc bal pr sub terminal
  have ge : g∣u := Nat.gcd_dvd_right ..
  have mshift : m ∣ ∏p∈S,(1+p) := by
    exact (Finset.prod_dvd_prod_of_dvd (s:=F) oddpart (fun p=>1+p) (fun _ _=>Nat.ordCompl_dvd ..)).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ sub)
  have all : g*m∣(2*(2^a*c))*∏p∈S,p := by
    rw [←bal]
    exact Nat.mul_dvd_mul ge mshift
  have cop_two : (g*m).Coprime 2 := by
    apply Nat.coprime_mul_iff_left.mpr
    have ctwo := (Nat.coprime_two_left.mpr hc).symm
    exact ⟨ctwo.coprime_dvd_left gc, ctwo.coprime_dvd_left mc⟩
  have cop_s : (g*m).Coprime (∏p∈S,p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    have cp : c.Coprime p := ((pr p hp).1.coprime_iff_not_dvd.mpr
      (fun e=> (pr p hp).2 (dvd_mul_of_dvd_right e _))).symm
    exact Nat.coprime_mul_iff_left.mpr ⟨cp.coprime_dvd_left gc, cp.coprime_dvd_left mc⟩
  have r := cop_s.dvd_of_dvd_mul_right all
  exact (cop_two.pow_right a).dvd_of_dvd_mul_left (cop_two.dvd_of_dvd_mul_left r)

theorem repeated_oddparts {a c : ℕ} {S F : Finset ℕ}
    (ha : 0<a) (hc : Odd c) (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*c) (bal : Balanced c a S)
    (sub : F⊆S) (shared : ∀p∈F,∃q∈S,p≠q ∧ oddpart p=oddpart q) :
    Nat.gcd c (sigma (2^a*c)) * ∏p∈F,oddpart p ∣ c := by
  apply seed_and_terminals ha hc pr bal sub
  intro p hp
  obtain ⟨q,hq,ne,eq⟩ := shared p hp
  exact repeated_terminal ha hc pr bal (sub hp) hq ne eq

theorem repeated_fiber_power {a c d : ℕ} {S F : Finset ℕ}
    (ha : 0<a) (hc : Odd c) (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*c) (bal : Balanced c a S)
    (sub : F⊆S) (same : ∀p∈F,oddpart p=d) (many : 2≤F.card) :
    Nat.gcd c (sigma (2^a*c)) * d^F.card ∣ c := by
  have nontrivial := one_lt_card.mp (show 1<F.card by omega)
  obtain ⟨x,hx,y,hy,xy⟩ := nontrivial
  have shared : ∀p∈F, ∃q∈S,p≠q ∧ oddpart p=oddpart q := by
    intro p hp
    by_cases px : p=x
    · exact ⟨y,sub hy,px ▸ xy,(same p hp).trans (same y hy).symm⟩
    · exact ⟨x,sub hx,px,(same p hp).trans (same x hx).symm⟩
  have cert := repeated_oddparts ha hc pr bal sub shared
  rwa [prod_congr rfl same,prod_const] at cert

#print axioms repeated_oddparts
#print axioms repeated_fiber_power
end RawShiftBudget
