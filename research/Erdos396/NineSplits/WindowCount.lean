import TightWindow

/-! Exact counts of admissible quotient residues in the first feasible window. -/
namespace CarryDigits
open Finset

private def push (p h : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (S ×ˢ Ico h p).image (fun z => p*z.1+z.2)

private theorem push_mem {p h m : ℕ} (p0 : 0<p) (S : Finset ℕ) :
    m ∈ push p h S ↔ (m / p) ∈ S ∧ h ≤ (m % p) := by
  constructor
  · rintro hx
    obtain ⟨⟨q,d⟩,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨hq,hd⟩ := mem_product.mp hz
    obtain ⟨hl,hu⟩ := mem_Ico.mp hd
    constructor
    · change (p*q+d)/p∈S
      rwa [Nat.add_comm,Nat.add_mul_div_left _ _ p0,Nat.div_eq_of_lt hu,zero_add]
    · change h ≤ (p*q+d) % p
      rwa [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hu]
  · rintro ⟨mem,lower⟩
    exact mem_image.mpr ⟨(m/p,m % p),mem_product.mpr ⟨mem,mem_Ico.mpr ⟨lower,Nat.mod_lt _ p0⟩⟩,
      by dsimp;rw [Nat.add_comm,Nat.mod_add_div]⟩

private theorem push_card (p h : ℕ) (hp : 0<p) (S : Finset ℕ) : (push p h S).card=S.card*(p-h) := by
  unfold push
  rw [card_image_of_injOn,card_product,Nat.card_Ico]
  intro x hx y hy he
  have hxl := (mem_Ico.mp (mem_product.mp hx).2).2
  have hyl := (mem_Ico.mp (mem_product.mp hy).2).2
  change p*x.1+x.2 = p*y.1+y.2 at he
  have r := congrArg (·%p) he
  simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hxl,Nat.mod_eq_of_lt hyl] at r
  apply Prod.ext _ r
  rw [r] at he
  exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_right_cancel he)

/-- Words of exactly k digits, counting leading zeros when the threshold permits. -/
private def words (p h : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | k+1 => push p h (words p h k)

private theorem words_card (p h : ℕ) (hp : 0<p) (k : ℕ) :
    (words p h k).card=(p-h)^k := by
  induction k with
  | zero => simp [words]
  | succ k ih => rw [words,push_card p h hp,ih,pow_succ]

private theorem digit_shift (p m s : ℕ) :
    digit (m/p) p s=digit m p (s+1) := by
  rw [digit,digit,Nat.div_div_eq_div_mul,pow_succ']

private theorem words_mem {p h : ℕ} (hp : 0<p) (k m : ℕ) :
    m∈words p h k ↔ m<p^k ∧ ∀s<k,h≤digit m p s := by
  induction k generalizing m with
  | zero => simp [words]
  | succ k ih =>
    rw [words,push_mem hp,ih,Nat.div_lt_iff_lt_mul hp,pow_succ]
    constructor
    · rintro ⟨⟨lim,all⟩,low⟩
      refine ⟨lim,?_⟩
      rintro (_|s) hs
      · simpa [digit] using low
      · simpa [←digit_shift] using all s (by omega)
    · rintro ⟨lim,all⟩
      refine ⟨⟨lim,fun s hs=>?_⟩,?_⟩
      · rw [digit_shift]
        exact all (s+1) (by omega)
      · simpa [digit] using all 0 (Nat.zero_lt_succ _)

private theorem automatic_cap {p k i m : ℕ} (hp : 1<p) (hi : 2*i<p) (bound : m<p^(k+1)) :
    p^(k+1)*m+i+(p^(k+1)*m+i)<p^(2*(k+1)+1) := by
  let Q := p^(k+1)
  have pos : 0<Q := Nat.pow_pos (by omega)
  have base : p≤Q := by simpa [Q] using Nat.pow_le_pow_right (by omega : 0<p) (by omega : 1≤k+1)
  have narrow := Nat.mul_le_mul_left Q (Nat.succ_le_of_lt bound)
  have scale := Nat.mul_le_mul_right (Q*Q) (show 2≤p by omega)
  change Q*m+i+(Q*m+i)<_
  rw [pow_succ,show 2*(k+1)=(k+1)*2 by omega,pow_mul,pow_two]
  change _<Q*Q*p
  change Q*(m+1)≤Q*Q at narrow
  nlinarith

/-- Among one full set of quotient residues modulo p^e, with p odd and e=k+1,
exactly ((p-1)/2)*((p+1)/2)^k meet the authentic carry-count requirement. -/
theorem exact_window_count (h k i : ℕ) (hp : 1<2*h+1) (hi : 2*i<2*h+1) :
    ((range ((2*h+1)^(k+1))).filter fun m =>
      k+1≤(hits ((2*h+1)^(k+1)*m+i) (2*h+1)).card).card=h*(h+1)^k := by
  let p := 2*h+1
  have p1 : 1<p := hp
  have p0 : 0<p := by omega
  have eq : (range (p^(k+1))).filter (fun m => k+1≤(hits (p^(k+1)*m+i) p).card) =
      push p (h+1) (words p h k) := by
    ext m
    rw [mem_filter,mem_range,push_mem p0,words_mem p0,Nat.div_lt_iff_lt_mul p0,←pow_succ]
    constructor
    · rintro ⟨bound,hit⟩
      obtain ⟨first,rest⟩ := (tight_digit_iff p1 (Nat.zero_lt_succ k) rfl hi (automatic_cap p1 hi bound)).mp hit
      refine ⟨⟨bound,?_⟩,?_⟩
      · intro s hs
        have d := rest (s+1) (by omega) (by omega)
        rw [digit_shift]
        dsimp [p] at d ⊢
        omega
      · simp only [digit,pow_zero,Nat.div_one] at first
        dsimp [p] at first ⊢
        omega
    · rintro ⟨⟨bound,rest⟩,first⟩
      refine ⟨bound,(tight_digit_iff p1 (Nat.zero_lt_succ k) rfl hi (automatic_cap p1 hi bound)).mpr ⟨?_,?_⟩⟩
      · simp only [digit,pow_zero,Nat.div_one]
        dsimp [p] at first ⊢
        omega
      · rintro (_|s) hs lim
        · omega
        have d := rest s (by omega)
        rw [digit_shift] at d
        dsimp [p] at d ⊢
        omega
  change ((range (p^(k+1))).filter _).card=_
  rw [eq,push_card p _ p0,words_card p _ p0,show p-(h+1)=h by dsimp [p];omega,
    show p-h=h+1 by dsimp [p];omega,Nat.mul_comm]

#print axioms exact_window_count
end CarryDigits
