import AtlasRegistered
import UnitaryKernelSupport
import PrimeUnitaryRange

/-! All support and exponent conclusions expressed for the registered
unitary-perfect predicate. -/
namespace PrimeAtlas

theorem unitary_only_seventeen {n q : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (three : n.factorization 3=2) (pr : q.Prime) (big : 3<q) (rep : 2≤n.factorization q)
    (simple : ∀p∈n.primeFactors,3<p → p≠q → n.factorization p=1) :
    q=17 ∧ 12≤n.factorization 2 ∧ n.factorization 2%8=4 ∧ 256∣n.factorization q ∧
      7∣n ∧ 11∣n ∧ 31∣n := by
  obtain ⟨lo,hi⟩ := PrimeCore.unitary_prime_range unit three pr big rep simple
  obtain ⟨S,sub,h⟩ := PrimeCore.unitary_kernel_support unit three pr (by omega) rep simple
  have eq : q=17 := by
    by_contra ne
    exact exclude_checked h rep ne (checks_of_prime pr lo hi ne)
  subst q
  obtain ⟨a,ra,_⟩ := seventeen_exponents h rep
  obtain ⟨m7,m11,m31⟩ := seventeen_forced h rep
  refine ⟨rfl,a,ra,PrimeCore.seventeen_exponent_256 h m11,?_,?_,?_⟩
  · exact Nat.dvd_of_mem_primeFactors (sub m7)
  · exact Nat.dvd_of_mem_primeFactors (sub m11)
  · exact Nat.dvd_of_mem_primeFactors (sub m31)

#print axioms unitary_only_seventeen
end PrimeAtlas
