import FeeForcing
import AtlasUnitary
import SeventeenDivisors

/-! Further support and binary-exponent conditions for the genuine q=17 branch. -/
namespace UnitChain

theorem unitary_support {n q : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (three : n.factorization 3=2) (pr : q.Prime) (big : 3<q) (rep : 2≤n.factorization q)
    (simple : ∀p∈n.primeFactors,3<p → p≠q → n.factorization p=1) :
    q=17 ∧ 92≤n.factorization 2 ∧ n.factorization 2%8=4 ∧ 512∣n.factorization q ∧
       7∣n ∧ 11∣n ∧ 13∣n ∧ 31∣n ∧ 43∣n ∧ 61∣n ∧ 67∣n := by
  obtain ⟨rfl,_,r8,_,d7,d11,d31⟩ := PrimeAtlas.unitary_only_seventeen unit three pr big rep simple
  obtain ⟨S,sub,h⟩ := PrimeCore.unitary_kernel_support unit three pr (by decide) rep simple
  obtain ⟨m13,m43,m61,m67⟩ := four_additional_primes h rep
  exact ⟨rfl,PrimeCore.binary_at_least_92 h rep,r8,PrimeCore.seventeen_exponent_512 h (PrimeAtlas.seventeen_eleven h rep),d7,d11,Nat.dvd_of_mem_primeFactors (sub m13),
    d31,Nat.dvd_of_mem_primeFactors (sub m43),Nat.dvd_of_mem_primeFactors (sub m61),Nat.dvd_of_mem_primeFactors (sub m67)⟩

#print axioms unitary_support
end UnitChain
