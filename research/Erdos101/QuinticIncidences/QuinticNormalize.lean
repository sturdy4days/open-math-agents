import QuinticCount

/-! Normalize any real quintic graph by an explicit affine change of plane
coordinates and transport each nonvertical line and its finite incidences. -/

noncomputable section
open Polynomial Finset
namespace QuinticNormalize

/-- The original abscissa is t + h. -/
def h (P : ℝ[X]) := -P.coeff 4 / (5 * P.leadingCoeff)

def u (P : ℝ[X]) :=
  (10*P.leadingCoeff*(h P)^2 + 4*P.coeff 4*h P + P.coeff 3) / P.leadingCoeff

def v (P : ℝ[X]) :=
  (10*P.leadingCoeff*(h P)^3 + 6*P.coeff 4*(h P)^2 + 3*P.coeff 3*h P + P.coeff 2) /
    P.leadingCoeff

/-- The linear coefficient in P(t+h). Its constant coefficient is P(h). -/
def shear (P : ℝ[X]) :=
  5*P.leadingCoeff*(h P)^4 + 4*P.coeff 4*(h P)^3 + 3*P.coeff 3*(h P)^2 +
    2*P.coeff 2*h P + P.coeff 1

theorem lead_ne {P : ℝ[X]} (hd : P.natDegree = 5) : P.leadingCoeff ≠ 0 := by
  intro e
  have := leadingCoeff_eq_zero.mp e
  simp_all

theorem eval_expansion {P : ℝ[X]} (hd : P.natDegree = 5) (x : ℝ) :
    P.eval x = P.leadingCoeff*x^5 + P.coeff 4*x^4 + P.coeff 3*x^3 +
      P.coeff 2*x^2 + P.coeff 1*x + P.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range' (n:=6) (by omega), ← P.coeff_natDegree, hd]
  simp [Finset.sum_range_succ]
  ring

theorem translated_eval {P : ℝ[X]} (hd : P.natDegree = 5) (t : ℝ) :
    P.eval (t+h P) = P.leadingCoeff*QuinticCount.graph (u P) (v P) t +
      shear P*t + P.eval (h P) := by
  have A := lead_ne hd
  have cancel : 5*P.leadingCoeff*h P = -P.coeff 4 := by
    unfold h
    field_simp
  have cu : P.leadingCoeff * u P =
      10*P.leadingCoeff*(h P)^2 + 4*P.coeff 4*h P + P.coeff 3 := by
    unfold u
    field_simp
  have cv : P.leadingCoeff * v P =
      10*P.leadingCoeff*(h P)^3 + 6*P.coeff 4*(h P)^2 + 3*P.coeff 3*h P + P.coeff 2 := by
    unfold v
    field_simp
  rw [eval_expansion hd, eval_expansion hd]
  unfold QuinticCount.graph shear
  linear_combination t^4*cancel - t^3*cu - t^2*cv

theorem normalized_graph {P : ℝ[X]} (hd : P.natDegree = 5) (t : ℝ) :
    (P.eval (t+h P) - shear P*t - P.eval (h P)) / P.leadingCoeff =
      QuinticCount.graph (u P) (v P) t := by
  apply (div_eq_iff (lead_ne hd)).2
  rw [translated_eval hd]
  ring

def abscissa (P : ℝ[X]) : ℝ ≃ ℝ where
  toFun x := x - h P
  invFun t := t + h P
  left_inv _ := by dsimp; ring
  right_inv _ := by dsimp; ring

/-- Original slope/intercept to normal slope/intercept, together with the inverse. -/
def lineEquiv (P : ℝ[X]) (hd : P.natDegree=5) : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun l := ((l.1-shear P)/P.leadingCoeff, (l.1*h P+l.2-P.eval (h P))/P.leadingCoeff)
  invFun l := (P.leadingCoeff*l.1 + shear P,
    P.leadingCoeff*l.2 + P.eval (h P) - (P.leadingCoeff*l.1+shear P)*h P)
  left_inv l := by
    have := lead_ne hd
    apply Prod.ext
    all_goals dsimp
    all_goals try field_simp
    all_goals ring
  right_inv l := by
    have := lead_ne hd
    apply Prod.ext
    all_goals dsimp
    all_goals try field_simp
    all_goals ring

/-- Forward and inverse maps on all points in the affine plane. -/
def pointEquiv (P : ℝ[X]) (hd : P.natDegree=5) : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun p := (p.1-h P, (p.2-shear P*(p.1-h P)-P.eval (h P))/P.leadingCoeff)
  invFun p := (p.1+h P, P.leadingCoeff*p.2 + shear P*p.1 + P.eval (h P))
  left_inv p := by
    have := lead_ne hd
    apply Prod.ext
    all_goals dsimp
    all_goals try field_simp
    all_goals ring
  right_inv p := by
    have := lead_ne hd
    apply Prod.ext
    all_goals dsimp
    all_goals try field_simp
    all_goals ring

/-- The linear part of the coordinate change. -/
def linearPart (P : ℝ[X]) (hd : P.natDegree=5) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun w := (w.1, (w.2-shear P*w.1)/P.leadingCoeff)
  invFun w := (w.1, P.leadingCoeff*w.2+shear P*w.1)
  left_inv w := by
    have := lead_ne hd
    apply Prod.ext
    · rfl
    · dsimp
      field_simp
      ring
  right_inv w := by
    have := lead_ne hd
    apply Prod.ext
    · rfl
    · dsimp
      field_simp
      ring
  map_add' s t := by
    apply Prod.ext
    · rfl
    · change ((s.2+t.2)-shear P*(s.1+t.1))/P.leadingCoeff =
        (s.2-shear P*s.1)/P.leadingCoeff + (t.2-shear P*t.1)/P.leadingCoeff
      ring
  map_smul' r t := by
    apply Prod.ext
    · rfl
    · change (r*t.2-shear P*(r*t.1))/P.leadingCoeff = r*((t.2-shear P*t.1)/P.leadingCoeff)
      ring

/-- Bundled affine equivalence of the original plane with the normalized plane. -/
def affineEquiv (P : ℝ[X]) (hd : P.natDegree=5) : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) where
  toEquiv := pointEquiv P hd
  linear := linearPart P hd
  map_vadd' p w := by
    apply Prod.ext
    · change w.1+p.1-h P=w.1+(p.1-h P)
      ring
    · change (w.2+p.2-shear P*(w.1+p.1-h P)-P.eval (h P))/P.leadingCoeff =
        (w.2-shear P*w.1)/P.leadingCoeff+(p.2-shear P*(p.1-h P)-P.eval (h P))/P.leadingCoeff
      ring

theorem point_incidence {P : ℝ[X]} (hd : P.natDegree=5) (p l : ℝ × ℝ) :
    (pointEquiv P hd p).2 = (lineEquiv P hd l).1*(pointEquiv P hd p).1+(lineEquiv P hd l).2
      ↔ p.2=l.1*p.1+l.2 := by
  dsimp [pointEquiv,lineEquiv]
  have := lead_ne hd
  field_simp
  constructor <;> intro a <;> linear_combination a

theorem point_graph {P : ℝ[X]} (hd : P.natDegree=5) (x : ℝ) :
    pointEquiv P hd (x,P.eval x) =
      (abscissa P x, QuinticCount.graph (u P) (v P) (abscissa P x)) := by
  apply Prod.ext
  · rfl
  · simpa [pointEquiv,abscissa] using normalized_graph hd (x-h P)

theorem graph_incidence {P : ℝ[X]} (hd : P.natDegree=5) (x : ℝ) (l : ℝ × ℝ) :
    QuinticCount.graph (u P) (v P) (abscissa P x) =
      (lineEquiv P hd l).1*(abscissa P x)+(lineEquiv P hd l).2 ↔ P.eval x=l.1*x+l.2 := by
  simpa only [point_graph hd] using point_incidence hd (x,P.eval x) l

theorem onLine_map {P : ℝ[X]} (hd : P.natDegree=5) (A : Finset ℝ) (l : ℝ×ℝ) :
    (QuinticCount.onLine A P.eval l).map (abscissa P).toEmbedding =
      QuinticCount.onLine (A.map (abscissa P).toEmbedding) (QuinticCount.graph (u P) (v P))
        (lineEquiv P hd l) := by
  ext t
  constructor
  · intro m
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp m
    obtain ⟨hA, hit⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨x,hA,rfl⟩,(graph_incidence hd x l).mpr hit⟩
  · intro m
    obtain ⟨hA, hit⟩ := Finset.mem_filter.mp m
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hA
    exact Finset.mem_map.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,(graph_incidence hd x l).mp hit⟩,rfl⟩

theorem onLine_card {P : ℝ[X]} (hd : P.natDegree=5) (A : Finset ℝ) (l : ℝ×ℝ) :
    (QuinticCount.onLine A P.eval l).card =
      (QuinticCount.onLine (A.map (abscissa P).toEmbedding) (QuinticCount.graph (u P) (v P))
        (lineEquiv P hd l)).card := by
  rw [←onLine_map hd,Finset.card_map]

/-- The original lines containing exactly k graph points, including only secants. -/
def originalLinesOfSize (P : ℝ[X]) (A : Finset ℝ) (k : ℕ) : Finset (ℝ×ℝ) :=
  (QuinticCount.secants A P.eval).filter fun l => (QuinticCount.onLine A P.eval l).card = k

theorem mem_originalLinesOfSize {P : ℝ[X]} {A : Finset ℝ} {l : ℝ × ℝ} {k : ℕ} (hk : 2≤k) :
    l ∈ originalLinesOfSize P A k ↔ (QuinticCount.onLine A P.eval l).card=k := by
  constructor
  · exact fun m => (Finset.mem_filter.mp m).2
  · intro e
    exact Finset.mem_filter.mpr ⟨QuinticCount.mem_secants (e.symm ▸ hk),e⟩

theorem linesOfSize_map {P : ℝ[X]} (hd : P.natDegree=5) (A : Finset ℝ) {k : ℕ} (hk : 2≤k) :
    (originalLinesOfSize P A k).map (lineEquiv P hd).toEmbedding =
      QuinticCount.linesOfSize (A.map (abscissa P).toEmbedding) (u P) (v P) k := by
  ext l
  constructor
  · intro m
    obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp m
    exact (QuinticCount.mem_linesOfSize hk).mpr <| (onLine_card hd A l).symm.trans
      ((mem_originalLinesOfSize hk).mp hl)
  · intro m
    let l₀ := (lineEquiv P hd).symm l
    have l₀eq : lineEquiv P hd l₀ = l := (lineEquiv P hd).apply_symm_apply l
    refine Finset.mem_map.mpr ⟨l₀,(mem_originalLinesOfSize hk).mpr ?_,l₀eq⟩
    rw [onLine_card hd A l₀,l₀eq]
    exact (QuinticCount.mem_linesOfSize hk).mp m

theorem weighted_count {P : ℝ[X]} (hd : P.natDegree=5) (A : Finset ℝ) :
    24*(originalLinesOfSize P A 4).card + 60*(originalLinesOfSize P A 5).card ≤
    (QuinticCount.zeros (A.map (abscissa P).toEmbedding) (u P) (v P)).card := by
  have bound := QuinticCount.weighted_count (A.map (abscissa P).toEmbedding) (u P) (v P)
  rw [← linesOfSize_map hd A (by decide : 2≤4), ← linesOfSize_map hd A (by decide : 2≤5),
    Finset.card_map,Finset.card_map] at bound
  exact bound

#print axioms affineEquiv
#print axioms weighted_count
#print axioms normalized_graph
#print axioms point_incidence
#print axioms onLine_card

end QuinticNormalize
