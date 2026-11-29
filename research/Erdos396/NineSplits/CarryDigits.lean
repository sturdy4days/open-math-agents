import Mathlib

/-! Exact carry transitions and the admissible digits in a tight window. -/
namespace CarryDigits
open Finset

def mark (n p k : ℕ) : Prop := p^k ≤ n%p^k+n%p^k
def digit (n p k : ℕ) : ℕ := (n/p^k)%p
def hits (n p : ℕ) := (Ico 1 (Nat.log p (n+n)+1)).filter (fun k=>p^k≤n%p^k+n%p^k)

theorem next_residue (n b p : ℕ) (bp : 0<b) (pp : 0<p) :
    n%(b*p)=n%b+b*((n/b)%p) := by
  have expr : n = (n%b+b*(n/b%p)) + (b*p)*(n/b/p) := by
    have a := Nat.mod_add_div n b
    have c := Nat.mod_add_div (n/b) p
    linear_combination (norm:=ring_nf) -a-b*c
  have bound : n%b+b*(n/b%p)<b*p := by
    have low := Nat.mod_lt n bp
    have high := Nat.mod_lt (n/b) pp
    have limit := Nat.mul_le_mul_left b (Nat.succ_le_of_lt high)
    nlinarith
  calc
    _ = ((n%b+b*(n/b%p))+(b*p)*(n/b/p))%(b*p) := by rw [←expr]
    _ = _ := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt bound]

theorem mark_succ (n p k : ℕ) (pp : 0<p) :
    mark n p (k+1) ↔ p≤2*digit n p k ∨ (p=2*digit n p k+1 ∧ mark n p k) := by
  let b := p^k
  let d := digit n p k
  let r := n%b
  have bp : 0<b := Nat.pow_pos pp
  have rb : r<b := Nat.mod_lt n bp
  unfold mark
  rw [pow_succ,next_residue n (p^k) p bp pp]
  change b*p≤r+b*d+(r+b*d) ↔ p≤2*d ∨ (p=2*d+1 ∧ b≤r+r)
  rcases le_or_gt p (2*d) with h|h
  · have bd := Nat.mul_le_mul_left b h
    constructor
    · exact fun _=>Or.inl h
    · intro _;nlinarith
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with eq|far
  · rw [←eq];simp only [Nat.not_succ_le_self, false_or,true_and]
    constructor <;> intro c <;> nlinarith
  · have high := Nat.mul_le_mul_left b (Nat.succ_le_of_lt far)
    constructor
    · intro c;exfalso;nlinarith
    · intro c;omega

theorem low_quiet {n p e i m : ℕ} (p1 : 1<p) (h : n = p^e*m+i) (hi : 2*i<p)
    {k : ℕ} (hk : 0<k) (ke : k≤e) : ¬mark n p k := by
  have low : p≤p^k := by simpa using (Nat.pow_le_pow_right (by omega : 0<p) hk)
  have d := dvd_mul_of_dvd_left (pow_dvd_pow p ke) m
  have nmod : n%p^k = i := by
    rw [h,Nat.add_mod,Nat.mod_eq_zero_of_dvd d,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
  unfold mark
  rw [nmod];omega

theorem quotient_digit {n p e i m : ℕ} (p1 : 1<p) (he : 0<e)
    (h : n=p^e*m+i) (hi : 2*i<p) (s : ℕ) : digit n p (e+s)=digit m p s := by
  have pe : p≤p^e := by simpa using Nat.pow_le_pow_right (by omega : 0<p) he
  have ndiv : n/p^e=m := by
    rw [h,Nat.add_comm,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (by omega),zero_add]
  simp only [digit,pow_add,←Nat.div_div_eq_div_mul,ndiv]

#print axioms mark_succ
end CarryDigits
