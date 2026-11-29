import ActualMass
import SevenCap
import MersenneSupplier

/-! A seven-prime residual cannot support a binary exponent of at least 90.
Each Mersenne terminal must divide the shift of a non-Mersenne supplier. -/
namespace MersenneMass
open Finset

private theorem exponent_eight {p : ℕ} (small : p≤397) :
    (p+1).factorization 2≤8 := by
  by_contra! large
  have d := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mpr
    (show 9≤(p+1).factorization 2 by omega)
  have sz := Nat.le_of_dvd (by omega : 0<p+1) d
  norm_num at sz
  omega

private theorem small_mersenne {p : ℕ} (prime : p.Prime) (n3 : p≠3) (small : p≤397)
    (pure : p+1=2^((p+1).factorization 2)) : p∈({7,31,127}:Finset ℕ) := by
  let j := (p+1).factorization 2
  have bound : j≤8 := exponent_eight small
  change p+1=2^j at pure
  interval_cases j <;> norm_num at pure <;>
    (first | subst p; norm_num at * | omega | (have eq : p=_ := Nat.eq_sub_of_add_eq pure; subst p; norm_num at *))

theorem actual_eight_nonmersenne {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (five : n.factorization 3=5)
    (large : 90≤n.factorization 2) :
    8≤((((FiveCount.support n).erase 31).erase 61).filter
      (fun p=>p+1≠2^((p+1).factorization 2))).card := by
  classical
  let S := FiveCount.support n
  let R := (S.erase 31).erase 61
  let Q := R.filter (fun p=>p+1≠2^((p+1).factorization 2))
  by_contra! small
  change Q.card<8 at small
  have supportEq : S=MersenneOwner.P n := by
    ext p
    simp only [S,FiveCount.support,MersenneOwner.P,mem_filter,mem_erase,mem_singleton]
    tauto
  have info (p) (hp:p∈S) : p.Prime ∧ p≠2 ∧ p≠3 := by
    obtain ⟨m,t,u⟩ := MersenneOwner.mem_P.mp (supportEq ▸ hp)
    exact ⟨Nat.prime_of_mem_primeFactors m,t,u⟩
  have spec (p) (hp:p∈R) : p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠31 := by
    obtain ⟨_,m⟩ := mem_erase.mp hp
    obtain ⟨r,sp⟩ := mem_erase.mp m
    obtain ⟨pp,n2,n3⟩ := info p sp
    exact ⟨pp,n2,n3,r⟩
  have bound (p) (hp:p∈S) (impure:p+1≠2^((p+1).factorization 2)) : p≤397 := by
    by_cases a : p=31
    · omega
    by_cases b : p=61
    · omega
    exact seven_prime_cap R (by omega : 14≤n.factorization 2) spec
      (actual_residual_mass unit onlyThree five) (show Q.card≤7 by omega)
      (mem_erase.mpr ⟨b,mem_erase.mpr ⟨a,hp⟩⟩) impure
  have allSmall (p) (hp:p∈S) : p≤397 := by
    by_cases pure : p+1=2^((p+1).factorization 2)
    · obtain ⟨pr,n2,n3⟩ := info p hp
      have ho : ordCompl[2] (p+1)=1 := by
        apply Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0<2) ((p+1).factorization 2))
        rw [Nat.mul_one]
        exact (Nat.ordProj_mul_ordCompl_eq_self (p+1) 2).trans pure
      have ib := MersenneOwner.mem_P.mp (supportEq ▸ hp)
      have lo := pr.two_le
      obtain ⟨y,⟨ym,py,d⟩,_⟩ := MersenneOwner.unique_mersenne_supplier unit onlyThree five ib.1
        (by omega) ho
      have cap := bound y (supportEq ▸ ym) (by
        intro h
        rw [h] at d
        exact n2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d)))
      omega
    · exact bound p hp pure
  have cover : S⊆Q∪{7,31,61,127} := by
    intro p hp
    by_cases p31 : p=31
    · subst p; simp
    by_cases p61 : p=61
    · subst p; simp
    by_cases pure : p+1=2^((p+1).factorization 2)
    · have inf := info p hp
      have m := small_mersenne inf.1 inf.2.2 (allSmall p hp) pure
      simp only [mem_insert,mem_singleton] at m
      apply mem_union_right
      simp only [mem_insert,mem_singleton]
      tauto
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨p61,mem_erase.mpr ⟨p31,hp⟩⟩,pure⟩)
  have num := (card_le_card cover).trans (card_union_le ..)
  have four : ({7,31,61,127}:Finset ℕ).card=4 := by decide
  rw [four] at num
  have sum : (∑p∈S,FiveCount.width p) ≤ S.card*8 := by
    calc
      _ ≤ ∑_p∈S,8 := sum_le_sum (fun i hi=>by
        simpa only [FiveCount.width,Nat.add_comm 1] using exponent_eight (allSmall i hi))
      _ = _ := by simp
  obtain ⟨ha,pr,_,eq⟩ := FiveCount.data unit onlyThree five
  have total := FiveCount.binary_sum ha pr eq
  change 2+(∑p∈S,FiveCount.width p)=_ at total
  omega

#print axioms actual_eight_nonmersenne
end MersenneMass
