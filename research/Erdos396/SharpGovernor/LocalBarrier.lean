import Reflection
import Mathlib.Data.Nat.ModEq

namespace SharpGovernor

/-- Each window term passes the prime's governor test, and the full product
passes the same prime's endpoint test, on every point of the progression. -/
def LocalBarrier (p e N : ℕ) : Prop :=
  ∀ n, N ≤ n → p^e ∣ n+1 →
    v p (n.descFactorial N) ≤ c p n ∧
      ∀ j, 0<j → j≤N → v p (n+1-j) ≤ c p (n+1-j)

/-- Extending a base-p expansion on the left preserves all its low carries. -/
theorem central_le_of_residue {p r x e : ℕ} (hp : p.Prime) (hr : 0<r) (hlt : r<p^e)
    (hx : x ≡ r [MOD p^e]) : c p r ≤ c p x := by
  have hbound : r+r<p^(e+1) := by
    rw [pow_succ]
    have := Nat.mul_le_mul_left (p^e) hp.two_le
    omega
  have hlog : Nat.log p (r+r) < e+1 := (Nat.log_lt_iff_lt_pow hp.one_lt (by omega)).mpr hbound
  let b := e+1+Nat.log p (x+x)+1
  have hb : Nat.log p (x+x) < b := by dsimp [b]; omega
  rw [c,c,Nat.centralBinom_eq_two_mul_choose,Nat.centralBinom_eq_two_mul_choose,two_mul,two_mul,
    v,v,Nat.factorization_choose' hp hlog,Nat.factorization_choose' hp hb]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hi
  obtain ⟨ha,hz⟩ := Finset.mem_Ico.mp hm
  have hiEq := hx.of_dvd (pow_dvd_pow p (show i≤e by omega))
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ha, by dsimp [b]; omega⟩, ?_⟩
  change x % p^i = r % p^i at hiEq
  rwa [hiEq]

/-- The full product demand equals the valuation of the window length factorial. -/
theorem window_val {p e n N : ℕ} (hp : p.Prime) (hn : N≤n) (hlt : N<p^e)
    (hs : p^e ∣ n+1) : v p (n.descFactorial N) = v p N.factorial := by
  induction N with
  | zero => simp [v]
  | succ i ih =>
    have hi := ih (by omega) (by omega)
    rw [Nat.descFactorial_succ,Nat.factorial_succ,
      val_mul (by omega : n-i ≠ 0) (Nat.descFactorial_pos.mpr (by omega)).ne',
      val_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),hi]
    congr 1
    apply val_near hp (by omega) (by omega) hlt
    rwa [show n-i+(i+1)=n+1 by omega]

theorem mersenne_val {p e : ℕ} (hp : p.Prime) (h : 1<p^e) : c p (p^e-1)=e := by
  have he := reflection hp (j:=1) (by decide) h
  have h1 : c p 1 = v p 2 := rfl
  simpa [h1,v] using he

/-- Exponents whose prime power fits inside the window fail at a translate
where one of the window terms is a large pure prime power. -/
theorem power_exceeds_window {p e N : ℕ} (hp : p.Prime) (h : LocalBarrier p e N) : N<p^e := by
  by_contra! hsmall
  let m := N+e+2
  let q := p^m
  let P := p^e
  have hP : 0<P := Nat.pow_pos hp.pos
  have hq : m<q := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp.two_le _)
  have hm : e ≤ m := by dsimp [m]; omega
  have hdq : P ∣ q := pow_dvd_pow p hm
  have hN : N≤q+P-1 := by dsimp [m] at hq; omega
  have hplus : q+P-1+1=q+P := by omega
  have hdiv : P ∣ q+P-1+1 := by rw [hplus]; exact dvd_add hdq (dvd_refl _)
  have ht := (h (q+P-1) hN hdiv).2 P hP hsmall
  rw [hplus,Nat.add_sub_cancel] at ht
  have hv : v p q=m := Nat.factorization_pow_self hp
  have hc : c p q=v p 2 := central_pow hp _
  have htwo : v p 2 ≤ 1 := by
    by_cases he : p=2
    · subst p; exact Nat.prime_two.factorization_self.le
    · have hlt : 2<p := lt_of_le_of_ne hp.two_le (Ne.symm he)
      rw [show v p 2=0 from Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) hlt)]
      decide
  dsimp [m] at hv
  omega

/-- The exact prime-local criterion for a window of positive length. -/
theorem local_barrier_iff {p e N : ℕ} (hp : p.Prime) (hN : 0<N) :
    LocalBarrier p e N ↔ N<p^e ∧ v p N.factorial ≤ e ∧
      ∀ j, 0<j → j≤N → 2*v p j + c p j ≤ e + v p 2 := by
  constructor
  · intro h
    have hP := power_exceeds_window hp h
    have ht : p^e-1+1=p^e := by omega
    have hd : p^e ∣ p^e-1+1 := by rw [ht]
    have ha := h (p^e-1) (by omega) hd
    rw [window_val hp (by omega) hP hd,mersenne_val hp (by omega)] at ha
    refine ⟨hP,ha.1,?_⟩
    intro j hj hjN
    have hb := ha.2 j hj hjN
    rw [ht] at hb
    have hx : v p (p^e-j) = v p j := val_near (e:=e) hp (by omega) hj (by omega) (by rw [Nat.sub_add_cancel (by omega : j≤p^e)])
    have hr := reflection hp hj (lt_of_le_of_lt hjN hP)
    omega
  · rintro ⟨hP,hfac,hterms⟩ n hn hd
    have hnp : p^e≤n+1 := Nat.le_of_dvd (by omega) hd
    have hres (j : ℕ) (hj : j≤N) : n+1-j ≡ p^e-j [MOD p^e] := by
      apply Nat.ModEq.add_right_cancel' j
      rw [Nat.sub_add_cancel (by omega : j≤n+1),Nat.sub_add_cancel (by omega : j≤p^e)]
      show (n+1) % p^e = p^e % p^e
      simp [Nat.mod_eq_zero_of_dvd hd]
    constructor
    · rw [window_val hp hn hP hd]
      have hb := central_le_of_residue hp (r:=p^e-1) (by omega) (by omega) (hres 1 (by omega))
      rw [mersenne_val hp (by omega),Nat.add_sub_cancel] at hb
      exact hfac.trans hb
    · intro j hj hjN
      have hx : v p (n+1-j)=v p j := by
        apply val_near hp (by omega) hj (lt_of_le_of_lt hjN hP)
        rwa [Nat.sub_add_cancel (by omega : j≤n+1)]
      have hb := central_le_of_residue hp (r:=p^e-j) (by omega) (by omega) (hres j hjN)
      have hr := reflection hp hj (lt_of_le_of_lt hjN hP)
      have ht := hterms j hj hjN
      omega

end SharpGovernor
