import LateSieve
import PrimeCover
import InfiniteFamily
import AtlasUnitary

/-! The finite sieve, seed constraints and incompatible pairs on authentic unitary-perfect numbers. -/

namespace BinarySeed
open PrimeCore

theorem every_small_prime {a f p : ℕ} {S : Finset ℕ} (h : Kernel a 17 f S)
    (hf : 2≤f) (hp : p.Prime) (odd : 2<p) (small : p≤241) : ¬p∣a := by
  have inc : consecutivePrimes ⊆ allExcluded := by decide +kernel
  exact no_listed_prime h hf (inc (listed_small hp odd small))

theorem registered_seed_results {a f : ℕ} (hf : 2≤f) (mem : a∈exponents (9*17^f)) :
    1004≤a ∧ (∀p : ℕ, p.Prime → (2 < p) → (p ≤ 241) → ¬p∣a) ∧ Squarefree ((2^a+1)*(17^f+1)) ∧
    a.Coprime (2^a+1) ∧ f.gcd (17^f+1)=2 ∧ (2^a+1).Coprime (17^f+1) := by
  obtain ⟨S,h⟩ := kernel_of_registered (by decide : Nat.Prime 17) (by decide) hf mem
  exact ⟨binary_at_least_1004 h hf,fun _ pr odd sm => every_small_prime h hf pr odd sm,
    seed_product_squarefree h hf,seed_coprimalities h hf⟩

theorem genuine_seed_results {n q : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (three : n.factorization 3=2) (pr : q.Prime) (big : 3<q) (rep : 2≤n.factorization q)
    (simple : ∀p∈n.primeFactors,3<p → p≠q → n.factorization p=1) :
    q=17 ∧ 1004≤n.factorization 2 ∧
      (∀p : ℕ, p.Prime → (2 < p) → (p ≤ 241) → ¬p∣n.factorization 2) ∧
      Squarefree ((2^(n.factorization 2)+1)*(17^(n.factorization q)+1)) ∧
      (n.factorization 2).Coprime (2^(n.factorization 2)+1) ∧
      (n.factorization q).gcd (17^(n.factorization q)+1)=2 := by
  obtain ⟨rfl,_⟩ := PrimeAtlas.unitary_only_seventeen unit three pr big rep simple
  obtain ⟨S,_,h⟩ := unitary_kernel_support unit three pr (by decide) rep simple
  obtain ⟨cop,g,_⟩ := seed_coprimalities h rep
  exact ⟨rfl,binary_at_least_1004 h rep,fun _ pp odd sm => every_small_prime h rep pp odd sm,
    seed_product_squarefree h rep,cop,g⟩

#print axioms registered_seed_results
#print axioms genuine_seed_results
end BinarySeed
