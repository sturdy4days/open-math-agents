import Reflection

/-! Closed form for the maximal valuation governing a simultaneous window. -/

namespace SharpGovernor

def closedMax (p N : ℕ) : ℕ :=
  2 * p.log N + v p 2 + if p ≠ 2 ∧ p ≤ 2 * (N / p^(p.log N)) then 1 else 0

/-- Below the first power of p there is just one possible carry in the central binomial. -/
private theorem central_digit {p u : ℕ} (hp : p.Prime) (hu : u < p) :
    c p u = if p ≤ 2*u then 1 else 0 := by
  have htwo := hp.two_le
  have hs : 2*u < p^2 := by nlinarith [Nat.mul_le_mul_left p htwo]
  have hlog : p.log (2*u) < 2 := Nat.log_lt_of_lt_pow' (by decide) hs
  simp only [c, v, Nat.centralBinom_eq_two_mul_choose, Nat.factorization_choose hp
    (show u ≤ 2*u by omega) hlog, show 2*u-u=u by omega,
    show Finset.Ico 1 2 = {(1:ℕ)} by decide, Finset.filter_singleton, pow_one, Nat.mod_eq_of_lt hu]
  by_cases h : p ≤ u+u <;> simp [two_mul, h]

private theorem scale_pow {p : ℕ} (hp : p.Prime) (r u : ℕ) :
    c p (p^r*u) = c p u := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ', mul_assoc, central_scale hp, ih]

private theorem normalized_score {p r u : ℕ} (hp : p.Prime) (hu : 0 < u) (hlt : u < p) :
    2*v p (p^r*u) + c p (p^r*u) = 2*r + (if p ≤ 2*u then 1 else 0) := by
  have hv : v p u=0 := Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hu hlt)
  rw [val_mul (pow_pos hp.pos r).ne' hu.ne', hv, add_zero, scale_pow hp,
    central_digit hp hlt, show v p (p^r) = r from Nat.factorization_pow_self hp]

private theorem leading_digit {p N : ℕ} (hp : p.Prime) (hN : 0 < N) :
    0 < N / p^(p.log N) ∧ N / p^(p.log N) < p := by
  have hP := pow_pos hp.pos (p.log N)
  refine ⟨Nat.div_pos (Nat.pow_log_le_self p hN.ne') hP, (Nat.div_lt_iff_lt_mul hP).mpr ?_⟩
  simpa [pow_succ'] using Nat.lt_pow_succ_log_self hp.one_lt N

private theorem closed_eq_digit {p N : ℕ} (hp : p.Prime) (hN : 0 < N) :
    closedMax p N = 2*(p.log N) + (if p ≤ 2*(N / p^(p.log N)) then 1 else 0) := by
  by_cases h : p=2
  · subst p
    have hpos := (leading_digit hp hN).1
    have hle : 2 ≤ 2 * (N / 2^(Nat.log 2 N)) := by omega
    simp [closedMax, v, hle, Nat.prime_two.factorization_self]
  · have hzero : v p 2=0 := Nat.factorization_eq_zero_of_not_dvd
      (fun d => h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d))
    simp [closedMax, h, hzero]

theorem score_le_closedMax {p N j : ℕ} (hp : p.Prime) (hN : 0 < N)
    (hj : 0 < j) (hjN : j ≤ N) : 2*v p j + c p j ≤ closedMax p N := by
  let r := p.log N
  have bound : v p j ≤ r :=
    Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd hj
      ((hp.pow_dvd_iff_le_factorization hj.ne').mpr le_rfl)).trans hjN)
  rcases lt_or_eq_of_le bound with hvr | hvr
  · have hlt : j < p^(r+1) := hjN.trans_lt (Nat.lt_pow_succ_log_self hp.one_lt N)
    have h := reflection hp hj hlt
    unfold closedMax
    change v p j < p.log N at hvr
    change c p (p^(p.log N+1)-j) + c p j + v p j = p.log N+1+v p 2 at h
    split <;> omega
  · have hd : p^r ∣ j := (hp.pow_dvd_iff_le_factorization hj.ne').mpr hvr.ge
    have eqj : p^r*(j/p^r)=j := Nat.mul_div_cancel' hd
    have hl : j / p^r ≤ N / p^r := Nat.div_le_div_right hjN
    have hu : 0 < j / p^r := Nat.div_pos (Nat.le_of_dvd hj hd) (pow_pos hp.pos _)
    have ht : j / p^r < p := hl.trans_lt (leading_digit hp hN).2
    have score := normalized_score (r:=r) hp hu ht
    rw [eqj] at score
    rw [score, closed_eq_digit hp hN]
    change _ ≤ 2*r + (if p ≤ 2*(N/p^r) then 1 else 0)
    split <;> split <;> omega

theorem closedMax_attained {p N : ℕ} (hp : p.Prime) (hN : 0 < N) :
    ∃ j, 1 ≤ j ∧ j ≤ N ∧ 2*v p j + c p j = closedMax p N := by
  let r := p.log N
  let u := N / p^r
  obtain ⟨hu, hlt⟩ := leading_digit hp hN
  refine ⟨p^r*u, Nat.mul_pos (pow_pos hp.pos r) hu, ?_, ?_⟩
  · exact Nat.mul_div_le N _
  · exact (normalized_score (r:=r) hp hu hlt).trans (closed_eq_digit hp hN).symm

end SharpGovernor
