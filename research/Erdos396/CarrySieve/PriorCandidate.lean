import CandidateScreen

/-! A certificate for offset thirteen in the 14-of-18 parameter from desk note 228832. -/
namespace PriorCandidate
open CandidateScreen

/-- Radix-four certificate evaluation following MrSeizy's Erdős 985 PR 2213. -/
private theorem power_eval (q p e f : ℕ) :
    (Nat.rec (motive := fun _ => ℕ → ℕ) (fun t => q^t % p)
      (fun _ prev t => (prev (t/4)^4*q^(t%4))%p) f e) = q^e%p := by
  induction f generalizing e with
  | zero => rfl
  | succ f ih =>
    change ((Nat.rec _ _ f (e/4))^4*q^(e%4))%p=_
    rw [ih,Nat.mul_mod,Nat.pow_mod (q^(e/4)%p),Nat.mod_mod,←Nat.pow_mod,
      ←Nat.mul_mod,←pow_mul,←pow_add]
    congr 2
    omega

private theorem lucas_nat {p a : ℕ} (hp : 1<p) (one : a^(p-1)%p=1)
    (few : ∀ q : ℕ, q.Prime → q∣p-1 → a^((p-1)/q)%p ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · have eq := (ZMod.natCast_eq_natCast_iff (a^(p-1)) 1 p).2 (by change _%p=1%p; rwa [Nat.mod_eq_of_lt hp])
    simpa only [Nat.cast_pow,Nat.cast_one] using eq
  · intro q hq hd eq
    apply few q hq hd
    have h := (ZMod.natCast_eq_natCast_iff (a^((p-1)/q)) 1 p).1 (by simpa only [Nat.cast_pow,Nat.cast_one] using eq)
    change _ % p = 1 % p at h
    rwa [Nat.mod_eq_of_lt hp] at h

private theorem prime_mem_of_dvd {p : ℕ} (hp : p.Prime) (L : List ℕ)
    (good : ∀ r ∈ L, r.Prime) (dv : p ∣ L.prod) : p ∈ L := by
  induction L with
  | nil => exact (hp.not_dvd_one dv).elim
  | cons x xs ih =>
    rcases hp.dvd_mul.mp (show p∣x*xs.prod from dv) with d | d
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (good x (by simp))).mp d))
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr=> good r (by simp [hr])) d))

private theorem cert380327 : Nat.Prime 380327 := by
  apply lucas_nat (a:=5) (by decide)
  · rw [← power_eval _ _ _ 10]; decide +kernel
  · intro q hq hd
    have allp : ∀r∈([2, 397, 479]:List ℕ), r.Prime := by
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl
      · norm_num1
      · norm_num1
      · norm_num1
    have m : q∈([2, 397, 479]:List ℕ) := prime_mem_of_dvd hq _ allp (by exact hd)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl <;> rw [← power_eval _ _ _ 10] <;> decide +kernel

private theorem cert389797 : Nat.Prime 389797 := by
  apply lucas_nat (a:=2) (by decide)
  · rw [← power_eval _ _ _ 10]; decide +kernel
  · intro q hq hd
    have allp : ∀r∈([2, 2, 3, 11, 2953]:List ℕ), r.Prime := by
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · norm_num1
      · norm_num1
      · norm_num1
      · norm_num1
      · norm_num1
    have m : q∈([2, 2, 3, 11, 2953]:List ℕ) := prime_mem_of_dvd hq _ allp (by exact hd)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl <;> rw [← power_eval _ _ _ 10] <;> decide +kernel

private theorem cert35081731 : Nat.Prime 35081731 := by
  apply lucas_nat (a:=3) (by decide)
  · rw [← power_eval _ _ _ 13]; decide +kernel
  · intro q hq hd
    have allp : ∀r∈([2, 3, 3, 5, 389797]:List ℕ), r.Prime := by
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · norm_num1
      · norm_num1
      · norm_num1
      · norm_num1
      · exact cert389797
    have m : q∈([2, 3, 3, 5, 389797]:List ℕ) := prime_mem_of_dvd hq _ allp (by exact hd)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl <;> rw [← power_eval _ _ _ 13] <;> decide +kernel

private theorem extracted_prime : Nat.Prime 285919414191953186497615109 := by
  apply lucas_nat (a:=2) (by decide)
  · rw [← power_eval _ _ _ 44]; decide +kernel
  · intro q hq hd
    have allp : ∀r∈([2, 2, 17, 43, 709, 1303, 7933, 380327, 35081731]:List ℕ), r.Prime := by
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num1
      · norm_num1
      · norm_num1
      · norm_num1
      · norm_num1
      · norm_num1
      · norm_num1
      · exact cert380327
      · exact cert35081731
    have m : q∈([2, 2, 17, 43, 709, 1303, 7933, 380327, 35081731]:List ℕ) := prime_mem_of_dvd hq _ allp (by exact hd)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [← power_eval _ _ _ 44] <;> decide +kernel


theorem prior_parameter_fails : ¬works 1638306042385943324723981896 := by
  exact reject (i:=12) (p:=285919414191953186497615109) (by decide) extracted_prime
    (by decide +kernel) (by decide) (by decide +kernel)

#print axioms prior_parameter_fails
end PriorCandidate
