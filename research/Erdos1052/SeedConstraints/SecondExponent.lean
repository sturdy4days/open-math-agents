import PrimitiveAnyBase
import PowerSquare
import AvoidanceProgression
import SeedSquarefree
import AtlasRegistered

/-! Excluded progressions at every fixed two-adic level of the exponent of 17. -/

namespace BinarySeed

theorem odd_part_pair_excludes {b l r t : ℕ} (hr : r.Prime) (r2 : 2<r)
    (odd : Odd t) (dt : l*r∣t) (ds : r∣b^l+1) : r^2 ∣ b^t+1 := by
  have dl : l∣t := (dvd_mul_right l r).trans dt
  have dr : r∣t := (dvd_mul_left r l).trans dt
  apply repeated_exponent_factor hr r2 dr
  obtain ⟨k,hk⟩ := dl
  have ko : Odd k := by
    apply Nat.odd_iff.mpr
    have e := Nat.odd_iff.mp odd
    rw [hk,Nat.mul_mod] at e
    rcases Nat.mod_two_eq_zero_or_one k with zero|one
    · simp [zero] at e
    · exact one
  have lift := Odd.nat_add_dvd_pow_add_pow (b^l) 1 ko
  rw [one_pow,←pow_mul,←hk] at lift
  exact ds.trans lift

theorem registered_secondary_progression (h : ℕ) {M c : ℕ} (hm : 0<M) (hc : Odd c) :
    ∃ x T : ℕ, 0<T ∧ ∀ k : ℕ, (x+T*k)%M=c%M ∧ Odd (x+T*k) ∧
      ∀a : ℕ, a ∉ PrimeCore.exponents (9*17^(2^h*(x+T*k))) := by
  let b : ℕ := 17^(2^h)
  have powpos : 0<2^h := by positivity
  have hb : 2≤b := by
    have e := Nat.pow_le_pow_right (by decide : 0<17) (show 1≤2^h by omega)
    simpa [b] using (show 2≤17^1 from by decide).trans e
  obtain ⟨l,lb,hl⟩ := Nat.exists_infinite_primes (2*M+b+3)
  have l2 : 2<l := by omega
  have avo : ¬l∣b+1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  obtain ⟨r,hr,ld,ds⟩ := prime_factor_order hb hl l2 avo
  have rr := hr.two_le
  have ldr : l∣r-1 := (dvd_mul_left l 2).trans ld
  have mr := Nat.le_of_dvd (by omega : 0<r-1) ldr
  obtain ⟨x,T,pos,all⟩ := progression_of_two_primes (m:=2*M) (by omega) hl hr (by omega) (by omega) c
  refine ⟨x,T,pos,?_⟩
  intro k
  obtain ⟨eq,d⟩ := all k
  have eM := eq.of_dvd (dvd_mul_left M 2)
  have two := eq.of_dvd (dvd_mul_right 2 M)
  have ot : Odd (x+T*k) := Nat.odd_iff.mpr (two.trans (show c ≡ 1 [MOD 2] from Nat.odd_iff.mp hc))
  refine ⟨eM,ot,?_⟩
  have lower := Nat.le_of_dvd ot.pos ((dvd_mul_right l r).trans d)
  have hf : 2 ≤ 2^h*(x+T*k) := by
    have cmp := Nat.mul_le_mul_right (x+T*k) (show 1≤2^h by omega)
    simp only [one_mul] at cmp
    omega
  intro a mem
  obtain ⟨S,ker⟩ := PrimeCore.kernel_of_registered (by decide : Nat.Prime 17) (by decide) hf mem
  have sq := (Nat.squarefree_mul_iff.mp (seed_product_squarefree ker hf)).2.2
  have dd := odd_part_pair_excludes hr (by omega) ot d ds
  rw [show b=17^(2^h) by rfl,←pow_mul] at dd
  exact Nat.squarefree_iff_prime_squarefree.mp sq r hr (by simpa [pow_two] using dd)

#print axioms registered_secondary_progression
end BinarySeed
