import Concentration
import SquareSieve
import ConcentrationInputs
import AutomaticExtension

/-! A large simple factor or an exceptional repeated source is needed when fewer
than the full multiplicity of 3967 distinct Euler factors supply it. -/
namespace RepeatedSuppliers
open Finset ThickLedger Repeated3967

private theorem one_mod_three {z:ℕ} (nz:z%3≠0) (nt:z%3≠2) : z%3=1 := by omega

private theorem order_branches {b e : ℕ} (dv : 3967∣b^e+1) :
    3967∣b+1 ∨ 3∣e ∨ 661∣e := by
  rcases ThickSource.linear_or_common_prime (by norm_num1 : Nat.Prime 3967) (by decide) dv
    with lin | ⟨l,pl,_,de,dm⟩
  · exact Or.inl lin
  change l ∣ 3*661 at dm
  obtain d|d := pl.dvd_mul.mp dm
  · have same := (Nat.prime_dvd_prime_iff_eq pl Nat.prime_three).mp d
    exact Or.inr (Or.inl (same ▸ de))
  · have same := (Nat.prime_dvd_prime_iff_eq pl (by norm_num1 : Nat.Prime 661)).mp d
    exact Or.inr (Or.inr (same ▸ de))

theorem actual_concentration {n : ℕ} {S : Finset ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (core : Core n S) (ok : ThinExtensions.Admissible S) (anchor : 3967∈S)
    (four : 4∣padicValNat 2 n) (fixed : first⊆simple n S)
    (low : ∀q:ℕ,q.Prime → q∣n → q<152 → q=2∨q=3∨q=5∨q=7∨q=19∨q=31)
    (absent : ∀q∈({991,1213,1783}:Finset ℕ),¬q∣n) :
    n.factorization 3967 ≤ (suppliers n 3967).card ∨
    (∃p∈simple n S, 3967^2∣p+1 ∧
      ((p=15611192287 ∧ ∀r∈n.primeFactors, 31∣r^n.factorization r+1 → r=p) ∨
        32229558271 ≤ p)) ∨
    (∃b∈S, b%3=1 ∧ Odd (n.factorization b) ∧ 3967^2∣b^n.factorization b+1 ∧
      (3967∣n.factorization b ∨ 3967^2∣b^3966-1) ∧
      (3967∣b+1 ∨ 3∣n.factorization b ∨ 661∣n.factorization b)) := by
  obtain spread|⟨p,pm,sq,special⟩ :=
    concentrated_or_dispersed up (by norm_num1 : Nat.Prime 3967) (by decide)
  · exact Or.inl spread
  right
  obtain ⟨fp,dv⟩ := mem_filter.mp pm
  have odd := ThickSource.exponent_odd (by norm_num1 : Nat.Prime 3967) (by decide) dv
  have prime := Nat.prime_of_mem_primeFactors fp
  by_cases repeated : p∈S
  · right
    have parity := (ThinExtensions.automatic_extension up core ok four S (by rfl) ok).2
    have nz : p%3 ≠ 0 := by
      intro d
      have eqn := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp (Nat.dvd_of_mod_eq_zero d)
      have bound := ThinExtensions.min_of_3967 ok anchor repeated
      omega
    have n2 : p%3 ≠ 2 := fun h => (Nat.not_even_iff_odd.mpr odd) (parity p repeated h)
    exact ⟨p,repeated,one_mod_three nz n2,odd,sq,special,order_branches dv⟩
  left
  have ne2 : p≠2 := by
    rintro rfl
    rw [Nat.factorization_def n Nat.prime_two] at odd
    obtain ⟨k,hk⟩ := four
    obtain ⟨t,ht⟩ := odd
    omega
  have sm : p∈simple n S := mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne2,fp⟩,repeated⟩
  have one := exponent_one up core sm
  rw [one,pow_one] at sq
  have large := Nat.le_of_dvd (Nat.succ_pos p) sq
  have used := no_occupied_shift up core fixed sm (by clear * - large; omega)
  obtain eqn|huge := simple_square_cutoff up fp one (low_support_2048 up core ok anchor fixed low absent) used sq
  · refine ⟨p,sm,sq,Or.inl ⟨eqn,?_⟩⟩
    have qm := fixed (by decide : 31∈first)
    have out := (mem_sdiff.mp qm).2
    have single : ¬31^2∣n := fun d=>out ((core 31).mpr ⟨by decide,by decide,d⟩)
    obtain ⟨b,_,uniq⟩ := ThickSource.one_factor up (factor_mem qm) (by decide) single
    have fd : 31∣p^n.factorization p+1 := by rw [one,pow_one,eqn]; decide
    intro r rm rd
    exact (uniq r ⟨rm,rd⟩).trans (uniq p ⟨fp,fd⟩).symm
  · exact ⟨p,sm,sq,Or.inr huge⟩

#print axioms actual_concentration
end RepeatedSuppliers
