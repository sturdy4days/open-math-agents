import Mathlib

/-! Selecting one child per nonleaf gives disjoint increasing chains in a prime-factor forest. -/

namespace SmoothForest

/-- A map picking a child of each parent is injective whenever every child has at most one parent. -/
theorem child_injective {P R : Finset ℕ} {f : ℕ → ℕ} (hR : R ⊆ P)
    (hf : ∀ p ∈ R, (f p).Prime ∧ 5 ≤ f p ∧ f p ∣ p+1)
    (unique : ∀ q : ℕ, q.Prime → 5 ≤ q → ∀ p ∈ P, ∀ p' ∈ P,
        q ∣ p+1 → q ∣ p'+1 → p=p') :
    Set.InjOn f (R : Set ℕ) := by
  intro p hp p' hp' heq
  obtain ⟨hq, hq5, hd⟩ := hf p hp
  have hd' : f p ∣ p'+1 := heq ▸ (hf p' hp').2.2
  exact unique _ hq hq5 p (hR hp) p' (hR hp') hd hd'

/-- Each nonleaf may select a residual prime child; their images are distinct. -/
theorem select_children {P R Q : Finset ℕ} (hR : R ⊆ P)
    (hchild : ∀ p ∈ R, ∃ q ∈ Q, q.Prime ∧ 5 ≤ q ∧ q ∣ p+1)
    (unique : ∀ q : ℕ, q.Prime → 5 ≤ q → ∀ p ∈ P, ∀ p' ∈ P,
        q ∣ p+1 → q ∣ p'+1 → p=p') :
    ∃ f : R → Q, Function.Injective f ∧ ∀ p : R, (f p : ℕ) ∣ (p : ℕ)+1 := by
  classical
  choose g hg using fun p : R => hchild p p.property
  let f (p : R) : Q := ⟨g p, (hg p).1⟩
  refine ⟨f, ?_, fun p => (hg p).2.2.2⟩
  intro p p' h
  have heq : g p = g p' := congrArg Subtype.val h
  apply Subtype.ext
  exact unique _ (hg p).2.1 (hg p).2.2.1 p (hR p.property) p' (hR p'.property)
    (hg p).2.2.2 (heq ▸ (hg p').2.2.2)

/-- A larger odd-prime component with child q must have successor at least 2q. -/
theorem double_child_dvd {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ p+1) : 2*q ∣ p+1 :=
  ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega)).mul_dvd_of_dvd_of_dvd
    (even_iff_two_dvd.mp (hp.odd_of_ne_two hp2).add_one) hd

/-- A child equal to minus one modulo three costs a factor of at least four in the next step. -/
theorem mixed_growth {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ p+1) (h3 : q % 3 = 2) : 4*q ≤ p+1 := by
  obtain ⟨k,hk⟩ := double_child_dvd hp hp2 hq hq5 hd
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
  have hk1 : k ≠ 1 := by
    rintro rfl
    rw [mul_one] at hk
    have hdp : 3 ∣ p := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hdp
    omega
  have hm := Nat.mul_le_mul_left (2*q) (show 2 ≤ k by omega)
  omega

end SmoothForest
