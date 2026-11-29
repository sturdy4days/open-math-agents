import SparsePowerCurve

/-! Descartes' rule gives the sharp interpolation bound on the positive part
of the power curve. -/
namespace SparsePowerCurve
open Finset
open scoped BigOperators Classical

private theorem variation_lt (P : Polynomial ℝ) (hP : P ≠ 0) :
    P.signVariations < P.support.card := by
  have count := Polynomial.card_support_eraseLead_add_one hP
  by_cases hz : P.eraseLead = 0
  · have eqn := P.eraseLead_add_monomial_natDegree_leadingCoeff
    rw [hz, zero_add] at eqn
    have v := Polynomial.signVariations_monomial P.natDegree P.leadingCoeff
    rw [eqn] at v
    simpa [v] using P.support_nonempty.mpr hP |>.card_pos
  · have prev := variation_lt P.eraseLead hz
    have upper := P.signVariations_le_eraseLead_succ
    omega
termination_by P.support.card
decreasing_by omega

private theorem support_count {F : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hd : F.totalDegree ≤ d) :
    F.support.card ≤ (d+2).choose 2 := by
  let triangle := (range (d+1)).sigma (fun k => range (k+1))
  let pick (m : Exponent) : (_ : ℕ) × ℕ := ⟨m 0 + m 1, m 0⟩
  have le : F.support.card ≤ triangle.card := by
    apply Finset.card_le_card_of_injOn pick
    · intro m hm
      have h := (MvPolynomial.le_totalDegree hm).trans hd
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
      simp [triangle, pick, h]
    · intro m hm n hn h
      have a := congrArg Sigma.fst h
      have b := congrArg (fun (p : (_ : ℕ) × ℕ) => p.2) h
      change m 0 + m 1 = n 0 + n 1 at a
      change m 0 = n 0 at b
      ext i
      fin_cases i <;> dsimp <;> omega
  suffices calcCard : triangle.card = (d+2).choose 2 by simpa [calcCard] using le
  simp only [triangle, card_sigma, card_range]
  clear le pick triangle hd F
  induction d with
  | zero => decide
  | succ d ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ (d+2) 1, Nat.choose_one_right]
    change (d+2).choose 2 + (d+1+1) = d+2 + (d+2).choose 2
    omega

private theorem transmitted {F : MvPolynomial (Fin 2) ℝ} (d : ℕ) :
    (pull d F).support.card ≤ F.support.card := by
  classical
  apply le_trans _ (card_image_le (s := F.support) (f := code d))
  apply card_le_card
  intro e he
  by_contra h
  have absent : ∀ t ∈ F.support, code d t ≠ e := by simpa using h
  have : (pull d F).coeff e = 0 := by
    rw [pull, Polynomial.finsetSum_coeff]
    exact sum_eq_zero (fun t ht => by simp [Polynomial.coeff_monomial, absent t ht])
  exact Polynomial.mem_support_iff.mp he this

theorem positive_parameter_zeros {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F ≠ 0) (hd : F.totalDegree ≤ d) (T : Finset ℝ) (hT : ∀ t ∈ T, 0 < t) :
    (T.filter (fun t => MvPolynomial.eval (point d t) F = 0)).card < (d+2).choose 2 := by
  classical
  let P := pull d F
  have nonzero : P ≠ 0 := pull_ne_zero hF hd
  let Z := T.filter (fun t => MvPolynomial.eval (point d t) F = 0)
  have contained : Z.val ⊆ P.roots.filter (0 < ·) := by
    intro t ht
    have hh := mem_filter.mp (Finset.mem_val.mp ht)
    apply Multiset.mem_filter.mpr
    exact ⟨(Polynomial.mem_roots nonzero).mpr (by simpa [Polynomial.IsRoot,P,eval_pull] using hh.2), hT t hh.1⟩
  have bd : Z.card ≤ P.roots.countP (0 < ·) := by
    rw [Multiset.countP_eq_card_filter]
    exact Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr contained)
  exact lt_of_le_of_lt (bd.trans P.roots_countP_pos_le_signVariations)
    ((variation_lt P nonzero).trans_le ((transmitted d).trans (support_count hd)))

theorem positive_graph_zeros {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F ≠ 0) (hd : F.totalDegree ≤ d) (T : Finset ℝ) (hT : ∀ t ∈ T, 0 < t) :
    ((T.image (graphPoint d)).filter
      (fun p => MvPolynomial.eval (fun i => p i) F = 0)).card < (d+2).choose 2 := by
  rw [Finset.filter_image]
  exact lt_of_le_of_lt card_image_le (positive_parameter_zeros hF hd T hT)

#print axioms positive_graph_zeros
end SparsePowerCurve
