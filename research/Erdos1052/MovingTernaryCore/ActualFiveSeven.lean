import FiveSeven
import SmallBinary
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2

/-! In a unitary perfect number whose only repeated odd prime is three,
at least one of five and seven occurs as a simple prime divisor. -/
namespace ThreeTail
open Finset FixedTail
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem support_five_or_seven {a e : ℕ} {S : Finset ℕ} (ha : 0<a) (he : 2≤e)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*3^e) (bal : Balanced a (3^e) S) : 5∈S ∨ 7∈S := by
  by_cases small : a≤4
  · exact small_binary_five_or_seven ha small he pr bal
  by_cases low : e≤3
  · exact small_three_five_or_seven (by omega) pr bal
  exact large_five_or_seven (by omega) (by omega) pr bal

theorem unitary_five_or_seven {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (u : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) : 5∣n ∨ 7∣n := by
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
      OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1.sigma_power_two_times ha ((by decide : Odd 3).pow)]
    have eq3 : FixedCore.sigma (3^e)=1+3^e := by
      simp [FixedCore.sigma, Nat.primeFactors_prime_pow (by omega : e≠0) Nat.prime_three,
        Nat.prime_three.factorization_pow]
    rw [eq3]
    change (2^a+1)*(1+3^e)*(∏p∈S,(p+1)) = 2^(a+1)*3^e*(∏p∈S,p) at identity
    simpa only [Nat.pow_succ, Nat.add_comm 1, mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using identity
  have divides (p) (m : p∈S) : p∣n :=
    Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp m).1)
  exact (support_five_or_seven ha he spec bal).imp (divides 5) (divides 7)

#print axioms unitary_five_or_seven
end ThreeTail
