import InfiniteFamily
import AvoidanceProgression

/-! Every compatible residue class contains a full progression of impossible binary exponents. -/

namespace BinarySeed

theorem registered_excluded_progression {M : ℕ} (hm : 0<M) (c : ℕ) (hc : c%8=4) :
    ∃ x T : ℕ, 0<T ∧ ∀ k : ℕ, (x+T*k)%M=c%M ∧ (x+T*k)%8=4 ∧
      ∀f : ℕ, 2≤f → x+T*k ∉ PrimeCore.exponents (9*17^f) := by
  obtain ⟨l,lb,hl⟩ := Nat.exists_infinite_primes (8*M+18)
  obtain ⟨r,hr,lr,_,forbid⟩ := registered_incompatible_primes hl (by omega)
  obtain ⟨x,T,pos,all⟩ := progression_of_two_primes (m:=8*M) (by omega) hl hr (by omega) (by omega) c
  refine ⟨x,T,pos,?_⟩
  intro k
  obtain ⟨eq,d⟩ := all k
  have eM := eq.of_dvd (dvd_mul_left M 8)
  have e8 := eq.of_dvd (dvd_mul_right 8 M)
  exact ⟨eM,e8.trans (show c ≡ 4 [MOD 8] by exact hc),fun f hf mem =>
    forbid _ _ hf mem ((dvd_mul_right l r).trans d) ((dvd_mul_left r l).trans d)⟩

#print axioms registered_excluded_progression
end BinarySeed
