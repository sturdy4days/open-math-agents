import Mathlib

/-! Finite translated vectors for short-block signed correlation estimates.
The second vector need only be bounded. The Gram entries of the translated
first vector are its short autocorrelations with an explicit endpoint loss. -/

namespace TruncatedTranslation
open Finset

def correlation (f g : ℕ → ℝ) (N h : ℕ) : ℝ :=
  ∑ n ∈ range N, f (n+1) * g (n+h+1)

def vec (f : ℕ → ℝ) (N h : ℕ) (z : Fin (2*N)) : ℝ :=
  if h ≤ z.val ∧ z.val < h+N then f (z.val-h+1) else 0

def test (g : ℕ → ℝ) (N : ℕ) (z : Fin (2*N)) : ℝ := g (z.val+1)

private theorem window (X h m : ℕ) (bound : h + m ≤ X) (F : ℕ → ℝ) :
    (∑ z ∈ range X, if h≤z ∧ z<h+m then F (z-h) else 0) = ∑ j ∈ range m, F j := by
  rw [←Finset.sum_filter]
  have interval : (range X).filter (fun z => h≤z ∧ z<h+m) = Ico h (h+m) := by
    ext z
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [interval,sum_Ico_eq_sum_range]
  simp

theorem mixed (f g : ℕ → ℝ) (N h : ℕ) (bound : h≤N) :
    (∑ z, vec f N h z * test g N z) = correlation f g N h := by
  let F (z : ℕ) := (if h≤z ∧ z<h+N then f (z-h+1) else 0) * g (z+1)
  change (∑ z : Fin (2*N), F z.val) = _
  rw [Fin.sum_univ_eq_sum_range]
  calc
    ∑ z∈range (2*N), F z = ∑ z∈range (2*N),
        if h≤z ∧ z<h+N then f (z-h+1)*g ((z-h)+h+1) else 0 := by
      apply sum_congr rfl
      intro z _
      by_cases mem : h≤z ∧ z<h+N
      · simp only [F, if_pos mem, Nat.sub_add_cancel mem.1]
      · simp [F,mem]
    _ = correlation f g N h := window _ _ _ (by omega) (fun j => f (j+1)*g (j+h+1))

theorem test_norm (g : ℕ → ℝ) (N : ℕ) (bounded : ∀x, |g x| ≤ 1) :
    (∑ z, (test g N z)^2) ≤ 2*(N:ℝ) := calc
  _ ≤ ∑ _z : Fin (2*N), (1:ℝ) := Finset.sum_le_sum (fun z _ => by
    have h := bounded (z.val+1)
    change (g (z.val+1))^2 ≤ 1
    nlinarith [sq_abs (g (z.val+1)), mul_self_le_mul_self (abs_nonneg _) h])
  _ = 2*(N:ℝ) := by simp

theorem gram_eq (f : ℕ → ℝ) (N i j : ℕ) (hij : i≤j) (hj : j≤N) :
    (∑ z, vec f N i z * vec f N j z) = correlation f f (N-(j-i)) (j-i) := by
  let F (z : ℕ) := (if i≤z ∧ z < i+N then f (z-i+1) else 0) *
    (if j≤z ∧ z < j+N then f (z-j+1) else 0)
  change (∑ z : Fin (2*N), F z.val) = _
  rw [Fin.sum_univ_eq_sum_range]
  calc
    ∑ z∈range (2*N), F z = ∑ z∈range (2*N), if j≤z ∧ z < j+(N-(j-i)) then
        f (z-j+1)*f ((z-j)+(j-i)+1) else 0 := by
      apply sum_congr rfl
      intro z _
      by_cases on : j≤z ∧ z < j+(N-(j-i))
      · have a : i≤z ∧ z < i+N := by omega
        have b : j≤z ∧ z < j+N := by omega
        simp only [F,if_pos a,if_pos b,if_pos on,show z-j+(j-i)=z-i by omega,mul_comm]
      · by_cases a : i≤z ∧ z < i+N
        · have b : ¬ (j≤z ∧ z < j+N) := by omega
          simp [F,b,on]
        · simp [F,a,on]
    _ = correlation f f (N-(j-i)) (j-i) :=
      window _ _ _ (by omega) (fun x => f (x+1)*f (x+(j-i)+1))

theorem gram_le (f : ℕ → ℝ) (bounded : ∀ x, |f x|≤1) (N i j : ℕ) (hij : i≤j) (hj : j≤N) :
    |∑ z, vec f N i z * vec f N j z| ≤ |correlation f f N (j-i)| + (j-i : ℕ) := by
  rw [gram_eq f N i j hij hj]
  let h := j-i
  have split : correlation f f N h = correlation f f (N-h) h +
      ∑ x∈range h, f (N-h+x+1)*f (N-h+x+h+1) := by
    unfold correlation
    nth_rw 1 [show N = (N-h)+h by dsimp [h]; omega]
    rw [sum_range_add]
  have tail : |∑ x∈range h, f (N-h+x+1)*f (N-h+x+h+1)| ≤ h := calc
    _ ≤ ∑ x∈range h, |f (N-h+x+1)*f (N-h+x+h+1)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _x∈range h, (1:ℝ) := sum_le_sum (fun x _ => by
      rw [abs_mul]
      exact (mul_le_mul (bounded _) (bounded _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
    _ = _ := by simp
  change |correlation f f (N-h) h| ≤ |correlation f f N h| + h
  calc
    _ = |correlation f f N h - ∑ x∈range h, f (N-h+x+1)*f (N-h+x+h+1)| := by rw [split]; simp
    _ ≤ _ := (abs_sub _ _).trans (add_le_add (le_refl _) tail)

#print axioms mixed
#print axioms test_norm
#print axioms gram_eq
#print axioms gram_le
end TruncatedTranslation
