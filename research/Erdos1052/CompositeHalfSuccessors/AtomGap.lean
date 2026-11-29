import Mathlib

/-! Bounded products of rational atoms whose only accumulation is from above at one. -/
namespace AtomGap
open Finset

abbrev Atom := ℕ × ℕ × ℕ
def value (s : Atom) : ℚ := (s.2.1 : ℚ) / s.2.2
def Good (s : Atom) : Prop :=
  2 ≤ s.1  ∧  0 < s.2.2  ∧  s.2.2 ≤ (s.1+1)*2^s.1  ∧ 
    1 ≤ value s  ∧  value s ≤ ((s.1+1:ℕ):ℚ)/(s.1-1:ℕ)

private theorem away_finite {r : ℚ} (hr : 1 < r) :
    ∃F : Finset Atom, ∀s, Good s  →  r < value s  →  s ∈ F := by
  obtain ⟨b,hb⟩ := exists_nat_gt (2/(r-1) : ℚ)
  let D := (b+2)*2^(b+1)
  refine ⟨(range (b+2)) ×ˢ ((range (3*D+1)) ×ˢ (range (D+1))), ?_⟩
  rintro ⟨i,j,k⟩ hg far
  obtain ⟨large,pos,kb,_,up⟩ := hg
  change 2 ≤ i at large
  change 0 < k at pos
  change k ≤ (i+1)*2^i at kb
  change (j:ℚ)/k  ≤  ((i+1:ℕ):ℚ)/(i-1:ℕ) at up
  change r < (j:ℚ)/k at far
  have i1 : 1 ≤ i := by omega
  have largeQ : (2:ℚ) ≤ i := by exact_mod_cast large
  rw [Nat.cast_sub i1,Nat.cast_add,Nat.cast_one] at up
  have ip : (0:ℚ) < i-1 := by linarith
  have hsmall := (lt_div_iff₀ ip).mp (far.trans_le up)
  have scale := (div_lt_iff₀ (by linarith : 0 < r-1)).mp hb
  have le : i ≤ b+1 := by
    by_contra! no
    have c : (b:ℚ)+1 ≤ i := by exact_mod_cast (by omega : b+1 ≤ i)
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.le) (show (0:ℚ) ≤ i-1-b by linarith)]
  have kD : k ≤ D := kb.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) le))
  have upper3 : (j:ℚ)/k ≤ 3 := up.trans ((div_le_iff₀ ip).mpr (by linarith))
  have jk := (div_le_iff₀ (show (0:ℚ) < k by exact_mod_cast pos)).mp upper3
  have jD : j ≤ 3*D := (show j ≤ 3*k by exact_mod_cast jk).trans (by omega)
  simp only [mem_product,mem_range]
  exact ⟨by omega,by omega,by omega⟩

private theorem finite_caps {ι : Type*} (F : Finset ι) (p : ι  →  ℚ  →  Prop) (t : ℚ)
    (h : ∀i ∈ F, ∃u < t, ∀y, p i y  →  y ≤ u) :
    ∃u < t, ∀i ∈ F, ∀y, p i y  →  y ≤ u := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨t-1,by linarith,by simp⟩
  | @insert a F ha ih =>
    obtain ⟨x,hx,bc⟩ := h a (mem_insert_self ..)
    obtain ⟨z,hz,rest⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    refine ⟨max x z,max_lt hx hz,?_⟩
    intro i hi y py
    rcases mem_insert.mp hi with rfl|hi
    · exact (bc y py).trans (le_max_left ..)
    · exact (rest i hi y py).trans (le_max_right ..)

private theorem prod_nonneg (L : List Atom) :
    0 ≤ (L.map value).prod := by
  induction L with
  | nil => simp
  | cons s l ih =>
    change 0 ≤ value s*(l.map value).prod
    exact mul_nonneg (by unfold value; positivity) ih

theorem upper (K : ℕ) (t : ℚ) (tp : 0 < t) :
    ∃u : ℚ, 0 < u  ∧  u < t  ∧  ∀L : List Atom, L.length ≤ K  → 
      (∀s ∈ L,Good s)  →  (L.map value).prod < t  →  (L.map value).prod ≤ u := by
  induction K generalizing t with
  | zero =>
    by_cases hi : 1 < t
    · refine ⟨1,by decide,hi,?_⟩
      rintro L h _ _
      have := List.length_eq_zero_iff.mp (by omega : L.length=0)
      simp [this]
    · refine ⟨t/2,by linarith,by linarith,?_⟩
      rintro L h _ lt
      have := List.length_eq_zero_iff.mp (by omega : L.length=0)
      simp [this] at lt
      exact (hi lt).elim
  | succ K ih =>
    obtain ⟨u,up,ut,bc⟩ := ih t tp
    let r : ℚ := (t/u+1)/2
    have rgt : 1 < r := by
      have := (lt_div_iff₀ up).mpr (by simpa using ut : 1*u < t)
      dsimp only [r]
      linarith
    have ru : r*u < t := by
      dsimp only [r]; field_simp; linarith
    obtain ⟨F,Fcap⟩ := away_finite rgt
    let P := fun (s : Atom) (v : ℚ) => Good s  ∧  ∃L : List Atom,
      L.length ≤ K  ∧  (∀x ∈ L,Good x)  ∧  value s*(L.map value).prod=v  ∧  v < t
    have caps (s : Atom) (_hs : s ∈ F) : ∃v < t, ∀y, P s y  →  y ≤ v := by
      by_cases gs : Good s
      · have sp : 0 < value s := lt_of_lt_of_le (by decide : (0:ℚ) < 1) gs.2.2.2.1
        obtain ⟨u',_,lt',bc'⟩ := ih (t/value s) (div_pos tp sp)
        refine ⟨value s*u',?_,?_⟩
        · simpa [mul_comm] using (lt_div_iff₀ sp).mp lt'
        · rintro y ⟨_,L,hL,good,rfl,lt⟩
          exact mul_le_mul_of_nonneg_left
            (bc' L hL good ((lt_div_iff₀ sp).mpr (by simpa [mul_comm] using lt))) sp.le
      · exact ⟨t-1,by linarith,fun y hy=>(gs hy.1).elim⟩
    obtain ⟨v,vt,fc⟩ := finite_caps F P t caps
    refine ⟨max (r*u) v,lt_of_lt_of_le (mul_pos (by linarith) up) (le_max_left ..),
      max_lt ru vt,?_⟩
    intro L hL allg lt
    cases L with
    | nil =>
      have one := bc [] (by simp) (by simp) lt
      exact (one.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr rgt.le) up.le] : u ≤ r*u)).trans (le_max_left ..)
    | cons s L =>
      have sk : L.length ≤ K := by simpa using hL
      have gs := allg s (by simp)
      have gL (x : Atom) (hx : x ∈ L) : Good x := allg x (List.mem_cons_of_mem s hx)
      change value s*(L.map value).prod < t at lt
      change value s*(L.map value).prod ≤ _
      by_cases small : value s ≤ r
      · have le := gs.2.2.2.1
        have ltL : (L.map value).prod < t := by
          exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right le (prod_nonneg L)) lt
        exact (mul_le_mul small (bc L sk gL ltL) (prod_nonneg L) (by linarith)).trans (le_max_left ..)
      · exact (fc s (Fcap s gs (lt_of_not_ge small)) _ ⟨gs,L,sk,gL,rfl,lt⟩).trans (le_max_right ..)

theorem bounded_gap (K : ℕ) :
    ∃δ : ℚ, 0 < δ  ∧  ∀L : List Atom, L.length ≤ K  →  (∀s ∈ L,Good s)  → 
    (L.map value).prod < 2  →  (L.map value).prod ≤ 2-δ := by
  obtain ⟨u,_,lt,bound⟩ := upper K 2 (by decide)
  exact ⟨2-u,by linarith,by simpa using bound⟩

#print axioms bounded_gap
end AtomGap
