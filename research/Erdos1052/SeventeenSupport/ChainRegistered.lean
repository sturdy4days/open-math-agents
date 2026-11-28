import FeeForcing
import SeventeenDivisors
namespace UnitChain

theorem registered_binary_restrictions {a f : ℕ} (hf : 2≤f)
    (mem : a∈PrimeCore.exponents (9*17^f)) : 92≤a ∧
      ¬3∣a ∧ ¬5∣a ∧ ¬7∣a ∧ ¬11∣a ∧ ¬13∣a ∧ ¬17∣a ∧ ¬19∣a := by
  obtain ⟨_,h⟩ := PrimeCore.kernel_of_registered (by decide : Nat.Prime 17) (by decide) hf mem
  exact ⟨PrimeCore.binary_at_least_92 h hf,PrimeCore.seven_binary_exclusions h (PrimeAtlas.seventeen_eleven h hf)⟩

theorem registered_seventeen_restrictions {a f : ℕ} (hf : 2≤f)
    (mem : a∈PrimeCore.exponents (9*17^f)) :
    512∣f ∧ f%4096≠2048 ∧ f%8192≠4096 ∧ f%16384≠8192 := by
  obtain ⟨_,h⟩ := PrimeCore.kernel_of_registered (by decide : Nat.Prime 17) (by decide) hf mem
  have m := PrimeAtlas.seventeen_eleven h hf
  exact ⟨PrimeCore.seventeen_exponent_512 h m,PrimeCore.later_exclusions h m⟩

#print axioms registered_binary_restrictions
#print axioms registered_seventeen_restrictions
#print axioms four_additional_primes
end UnitChain
