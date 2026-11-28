import ClosedMax
import LocalBarrier
import Mathlib.FieldTheory.Finite.Basic

namespace SharpGovernor

/-- The prime's two tests on the progression of arbitrary modulus M. -/
def Progression (p M N : ℕ) : Prop :=
  ∀ n, N ≤ n → M ∣ n+1 → v p (n.descFactorial N) ≤ c p n ∧
    ∀ j, 0<j → j≤N → v p (n+1-j) ≤ c p (n+1-j)

def leastExponent (p N : ℕ) : ℕ :=
  max (p.log N+1) (max (v p N.factorial) (closedMax p N - v p 2))

theorem local_barrier_iff_least {p e N : ℕ} (hp : p.Prime) (hN : 0<N) :
    LocalBarrier p e N ↔ leastExponent p N ≤ e := by
  rw [local_barrier_iff hp hN,← Nat.log_lt_iff_lt_pow hp.one_lt hN.ne',leastExponent,max_le_iff,max_le_iff]
  constructor
  · rintro ⟨hP,hf,hg⟩
    obtain ⟨j,hj,hjN,he⟩ := closedMax_attained hp hN
    have := hg j hj hjN
    exact ⟨by omega,hf,by omega⟩
  · rintro ⟨hP,hf,hg⟩
    refine ⟨by omega,hf,fun j hj hjN => ?_⟩
    have := score_le_closedMax hp hN hj hjN
    omega

/-- Any progression satisfying the tests must clear the entire window in its
p-primary part, irrespective of its coprime cofactor. -/
theorem power_exceeds_on_progression {p e Q N : ℕ} (hp : p.Prime) (hQ : 0<Q)
    (hc : p.Coprime Q) (h : Progression p (p^e*Q) N) : N<p^e := by
  by_contra! small
  let P := p^e
  let b := 2*Q-1
  let k := c p b + N + 2
  let r := Q.totient*k
  let x := p^(e+r)*b
  have htot : 0<Q.totient := Nat.totient_pos.mpr hQ
  have hkr : k≤r := Nat.le_mul_of_pos_left k htot
  have hb : 0<b := by dsimp [b]; omega
  have hpP : 0<P := Nat.pow_pos hp.pos
  have hxbase : e+r < p^(e+r) := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _)
  have hxx : p^(e+r) ≤ x := Nat.le_mul_of_pos_right _ hb
  have hxs : x = P*(p^r*b) := by simp [x,P,pow_add,Nat.mul_assoc]
  have hres : p^r ≡ 1 [MOD Q] := by
    simpa [r,pow_mul] using (Nat.ModEq.pow_totient hc).pow k
  have hbdiv : Q ∣ p^r*b+1 := by
    have he : p^r*b+1 ≡ b+1 [MOD Q] := by simpa using (hres.mul_right b).add_right 1
    have hbq : Q ∣ b+1 := by dsimp [b]; rw [Nat.sub_add_cancel (by omega : 1≤2*Q)]; exact dvd_mul_left _ _
    exact (Nat.ModEq.dvd_iff he (dvd_refl Q)).mpr hbq
  let n := x+P-1
  have hn : N≤n := by dsimp [n]; dsimp [k] at hkr; omega
  have hnplus : n+1=x+P := by dsimp [n]; omega
  have hdiv : P*Q ∣ n+1 := by
    rw [hnplus,hxs, ← Nat.mul_succ]
    exact Nat.mul_dvd_mul_left P hbdiv
  have ht := (h n hn hdiv).2 P hpP small
  rw [hnplus,Nat.add_sub_cancel] at ht
  have hv : e+r ≤ v p x := (hp.pow_dvd_iff_le_factorization (show x≠0 by omega)).mp (dvd_mul_right _ b)
  have hscale (a : ℕ) : c p (p^a*b)=c p b := by
    induction a with
    | zero => simp
    | succ a ih => rw [pow_succ',mul_assoc,central_scale hp,ih]
  have hf : c p x = c p b := hscale _
  dsimp [k] at hkr
  omega

end SharpGovernor
