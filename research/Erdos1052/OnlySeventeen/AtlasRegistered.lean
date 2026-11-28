import AtlasComplete
import AtlasExclusion
import PrimeCoreRange
import SeventeenForced
import SeventeenExponent

namespace PrimeAtlas

/-- With fixed 3² and one other repeated odd prime, only q=17 can
have a nonempty registered exponent set. -/
theorem registered_only_seventeen {q f : ℕ} (pr : q.Prime) (big : 3<q) (hf : 2≤f)
    (possible : (PrimeCore.exponents (9*q^f)).Nonempty) : q=17 := by
  obtain ⟨lo,hi⟩ := PrimeCore.registered_prime_range pr big hf possible
  by_contra ne
  obtain ⟨a,m⟩ := possible
  obtain ⟨S,h⟩ := PrimeCore.kernel_of_registered pr (by omega) hf m
  exact exclude_checked h hf ne (checks_of_prime pr lo hi ne)

theorem registered_empty_unless_seventeen {q f : ℕ} (pr : q.Prime) (big : 3<q) (hf : 2≤f)
    (ne : q≠17) : PrimeCore.exponents (9*q^f)=∅ := by
  by_contra h
  exact ne (registered_only_seventeen pr big hf (Set.nonempty_iff_ne_empty.mpr h))

theorem registered_exponent_restriction {a f : ℕ} (hf : 2≤f)
    (mem : a∈PrimeCore.exponents (9*17^f)) : 12≤a ∧ a%8=4 ∧ 4≤f ∧ f%4=0 := by
  obtain ⟨S,h⟩ := PrimeCore.kernel_of_registered (by decide : Nat.Prime 17) (by decide) hf mem
  exact seventeen_exponents h hf
theorem registered_power_of_two {a f : ℕ} (hf : 2≤f)
    (mem : a∈PrimeCore.exponents (9*17^f)) : 256∣f := by
  obtain ⟨S,h⟩ := PrimeCore.kernel_of_registered (by decide : Nat.Prime 17) (by decide) hf mem
  exact PrimeCore.seventeen_exponent_256 h (seventeen_eleven h hf)

end PrimeAtlas
