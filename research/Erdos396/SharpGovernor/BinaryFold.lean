import LocalBarrier

namespace SharpGovernor

theorem binary_balance (n : ℕ) : c 2 n + v 2 n.factorial = n := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n≤2*n by omega)
  rw [show 2*n-n=n by omega] at h
  have h₁ := congrArg (v 2) h
  have hc : (2*n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [val_mul (mul_ne_zero hc n.factorial_ne_zero) n.factorial_ne_zero,
    val_mul hc n.factorial_ne_zero] at h₁
  have ht : v 2 (2*n).factorial = v 2 n.factorial + n := Nat.factorization_factorial_mul Nat.prime_two
  rw [c,Nat.centralBinom_eq_two_mul_choose]
  omega

theorem binary_odd (n : ℕ) : c 2 (2*n+1) = c 2 n + 1 := by
  have h := binary_balance (2*n+1)
  have h₂ := binary_balance n
  have hv : v 2 (2*n).factorial = v 2 n.factorial + n := Nat.factorization_factorial_mul Nat.prime_two
  rw [Nat.factorial_succ,val_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),hv,
    show v 2 (2*n+1) = 0 from Nat.factorization_eq_zero_of_not_dvd (by omega)] at h
  omega

theorem binary_subadditive (a b : ℕ) : c 2 (a+b) ≤ c 2 a + c 2 b := by
  have h := Nat.choose_mul_factorial_mul_factorial (show b≤a+b by omega)
  rw [Nat.add_sub_cancel] at h
  have h₁ := congrArg (v 2) h
  have hc : (a+b).choose b ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [val_mul (mul_ne_zero hc b.factorial_ne_zero) a.factorial_ne_zero,
    val_mul hc b.factorial_ne_zero] at h₁
  have := binary_balance a
  have := binary_balance b
  have := binary_balance (a+b)
  omega

/-- A binary expansion may be evaluated in two blocks without changing its weight. -/
theorem binary_append (e a r : ℕ) (hr : r < 2^e) : c 2 (2^e*a+r) = c 2 a + c 2 r := by
  induction e generalizing r with
  | zero =>
    have : r=0 := by simpa using hr
    subst r
    simp [c,v]
  | succ e ih =>
    rw [pow_succ] at hr ⊢
    have hb := ih (r/2) (by omega)
    have hv : 2^e*2*a = 2*(2^e*a) := by ac_rfl
    rw [hv]
    rcases Nat.mod_two_eq_zero_or_one r with h | h
    · have eq : r=2*(r/2) := by omega
      conv_lhs => rw [eq, ← Nat.mul_add, central_scale Nat.prime_two]
      conv_rhs => rw [eq, central_scale Nat.prime_two]
      exact hb
    · have eq : r=2*(r/2)+1 := by omega
      conv_lhs => rw [eq, ← Nat.add_assoc, ← Nat.mul_add, binary_odd]
      conv_rhs => rw [eq, binary_odd]
      omega

/-- Every integer ending in −1 modulo a Mersenne number has at least m−1 set bits. -/
theorem mersenne_weight {m : ℕ} (hm : 2≤m) (n : ℕ) (hdiv : 2^m-1 ∣ n+1) : m-1 ≤ c 2 n := by
  let B := 2^m
  have hB : 4≤B := Nat.pow_le_pow_right (by decide : 0<2) hm
  induction n using Nat.strong_induction_on with
  | h n ih =>
    change B-1 ∣ n+1 at hdiv
    by_cases hn : n < B
    · obtain ⟨t,ht⟩ := hdiv
      have tpos : 0<t := by by_contra! hz; simp_all
      have ts : t<2 := by
        by_contra! h
        have := Nat.mul_le_mul_left (B-1) h
        omega
      have he : t=1 := by omega
      rw [he,mul_one] at ht
      have hsplit : m-1+1=m := by omega
      have hm2 : 2≤2^(m-1) := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤m-1 by omega)
      have hp : B=2^(m-1)*2 := by change 2^m=_; conv_lhs => rw [← hsplit,pow_succ]
      rw [show n=2*(2^(m-1)-1) by omega,central_scale Nat.prime_two,mersenne_val Nat.prime_two (by omega)]
    · let a := n/B
      let r := n%B
      have hrep : B*a+r=n := Nat.div_add_mod _ _
      have hr : r<B := Nat.mod_lt _ (by omega)
      have hapos : 0<a := Nat.div_pos (by omega) (by omega)
      have ha : a+r<n := by nlinarith
      have hred : B-1 ∣ a+r+1 := by
        have he : n+1=(B-1)*a+(a+r+1) := by
          calc n+1 = B*a+r+1 := by omega
               _ = (B-1)*a+(a+r+1) := by rw [Nat.sub_mul]; have := Nat.mul_le_mul_right a (show 1≤B by omega); omega
        rw [he] at hdiv
        exact (Nat.dvd_add_iff_right (dvd_mul_right (B-1) a)).mpr hdiv
      have h := ih (a+r) ha hred
      have hsum := binary_subadditive a r
      have hb := binary_append m a r hr
      change c 2 (B*a+r)=_ at hb
      rw [hrep] at hb
      omega

/-- Odd-cofactor Mersenne divisibility supplies binary carries beyond the low block. -/
theorem binary_cofactor {m e n N : ℕ} (hm : 2≤m) (hn : N≤n) (hpos : 0<N) (hN : N<2^e)
    (hd : 2^e*(2^m-1) ∣ n+1) (hfac : v 2 N.factorial ≤ e+(m-1))
    (hterms : ∀ j, 0<j → j≤N → 2*v 2 j + c 2 j ≤ e+1+(m-1)) :
    v 2 (n.descFactorial N) ≤ c 2 n ∧ ∀ j, 0<j → j≤N → v 2 (n+1-j) ≤ c 2 (n+1-j) := by
  obtain ⟨t,ht⟩ := hd
  let z := (2^m-1)*t
  let P := 2^e
  have hz : n+1=P*z := by simpa [P,z,Nat.mul_assoc] using ht
  have hzpos : 0<z := by
    by_contra! he
    have hz0 : z=0 := by omega
    rw [hz0,mul_zero] at hz
    omega
  have hdp : P ∣ n+1 := ⟨z,hz⟩
  have hwt : m-1 ≤ c 2 (z-1) := by
    apply mersenne_weight hm
    rw [Nat.sub_add_cancel (by omega : 1≤z)]
    exact dvd_mul_right _ t
  have happ (j : ℕ) (hj : 0<j) (hjN : j≤N) : c 2 (n+1-j) = c 2 (z-1) + c 2 (P-j) := by
    have hjP : j<P := lt_of_le_of_lt hjN hN
    have hp : P*(z-1)+P=P*z := by rw [← Nat.mul_succ, show (z-1).succ=z by omega]
    rw [show n+1-j=P*(z-1)+(P-j) by omega]
    exact binary_append e (z-1) (P-j) (by change P-j<P; omega)
  constructor
  · rw [window_val Nat.prime_two hn hN hdp]
    have h := happ 1 (by decide) hpos
    have hv : c 2 (P-1)=e := mersenne_val Nat.prime_two (by omega)
    rw [Nat.add_sub_cancel,hv] at h
    omega
  · intro j hj hjN
    have hr := reflection Nat.prime_two hj (hN.trans_le' hjN)
    have hv : v 2 (n+1-j)=v 2 j := by
      apply val_near (p:=2) (e:=e) Nat.prime_two (by omega) hj (by omega)
      rwa [Nat.sub_add_cancel (by omega : j≤n+1)]
    have hb := happ j hj hjN
    have ht := hterms j hj hjN
    have htwo : v 2 2 = 1 := Nat.prime_two.factorization_self
    change c 2 (P-j) + c 2 j + v 2 j = e + v 2 2 at hr
    omega

end SharpGovernor
