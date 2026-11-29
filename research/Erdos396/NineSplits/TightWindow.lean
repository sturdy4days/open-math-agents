import CarryDigits

/-! A complete digit test in the first feasible window above the forced suffix. -/
namespace CarryDigits
open Finset

theorem mark_bound {n p k : ℕ} (p1 : 1<p) (h : mark n p k) : k≤Nat.log p (n+n) := by
  have rem := Nat.mod_le n (p^k)
  exact Nat.le_log_of_pow_le p1 (h.trans (Nat.add_le_add rem rem))

theorem tight_hits {n p e i m : ℕ} (p1 : 1<p) (he : 0<e) (shape : n=p^e*m+i)
    (low : 2*i<p) (cap : n+n<p^(2*e+1)) :
    e≤(hits n p).card ↔ ∀s<e,mark n p (e+s+1) := by
  classical
  let R := Ico (e+1) (2*e+1)
  have sub : hits n p⊆R := by
    intro k h
    obtain ⟨bounds,val⟩ := mem_filter.mp h
    have r := mem_Ico.mp bounds
    have ul := Nat.log_lt_of_lt_pow' (by omega : 2*e+1≠0) cap
    have ll : e<k := by
      by_contra! hle
      exact low_quiet p1 shape low r.1 hle val
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have sz : R.card=e := by simp [R];omega
  constructor
  · intro cnt
    have eq := eq_of_subset_of_card_le sub (sz ▸ cnt)
    intro s sl
    have belongs : e+s+1∈R := mem_Ico.mpr ⟨by omega,by omega⟩
    rw [←eq] at belongs
    exact (mem_filter.mp belongs).2
  · intro all
    rw [←sz]
    apply card_le_card
    intro k hk
    have b := mem_Ico.mp hk
    have s : k-(e+1)<e := by omega
    have h := all (k-(e+1)) s
    rw [show e+(k-(e+1))+1=k by omega] at h
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,Nat.lt_succ_of_le (mark_bound p1 h)⟩,h⟩

theorem run_iff_digits {n p e i m r : ℕ} (p1 : 1<p) (he : 0<e) (hr : 0<r)
    (shape : n=p^e*m+i) (low : 2*i<p) :
    (∀s<r,mark n p (e+s+1)) ↔
    p≤2*digit m p 0 ∧ ∀s,0<s → s<r → p≤2*digit m p s+1 := by
  have rule (s : ℕ) := (mark_succ n p (e+s) (by omega)).trans (by
    rw [quotient_digit p1 he shape low s])
  have quiet : ¬mark n p e := low_quiet p1 shape low he le_rfl
  constructor
  · intro h
    have f := (rule 0).mp (h 0 hr)
    simp only [Nat.add_zero] at f
    refine ⟨f.resolve_right (fun h=>quiet h.2),?_⟩
    intro s _ sr
    rcases (rule s).mp (h s sr) with large|tie <;> omega
  · rintro ⟨first,others⟩ s hs
    induction s with
    | zero => exact (rule 0).mpr (Or.inl first)
    | succ j ih =>
      apply (rule _).mpr
      by_cases yes : p≤2*digit m p (j+1)
      · exact Or.inl yes
      · have cap := others (j+1) (by omega) hs
        exact Or.inr ⟨by omega,by simpa only [←Nat.add_assoc] using ih (by omega)⟩

theorem tight_digit_iff {n p e i m : ℕ} (p1 : 1<p) (he : 0<e) (shape : n=p^e*m+i)
    (low : 2*i<p) (cap : n+n<p^(2*e+1)) :
    e≤(hits n p).card ↔ p≤2*digit m p 0 ∧ ∀s,0<s → s<e → p≤2*digit m p s+1 :=
  (tight_hits p1 he shape low cap).trans (run_iff_digits p1 he he shape low)

#print axioms tight_digit_iff
end CarryDigits
