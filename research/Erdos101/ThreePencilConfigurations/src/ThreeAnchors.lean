import AnchoredIteration

/-! Specialization to the three specified centers and pointwise rich-line
hypotheses of the registered reduction #41675 H2. -/

open Finset EuclideanGeometry
open scoped Classical

namespace OMA.Erdos101Pencils

private theorem line_degree {S : Finset ℝ²} {p : ℝ²}
    (A : Finset (AffineSubspace ℝ ℝ²)) (good : ∀ L ∈ A, p∈L ∧ L∈linesWithPointsFor 4 (S : Set ℝ²)) :
    A.card ≤ (S.filter (rich S p)).card := by
  classical
  let f := fun q : ℝ² => line[ℝ,q,p]
  have cover : A ⊆ (S.filter (rich S p)).image f := by
    intro L lm
    obtain ⟨pl,richL⟩ := good L lm
    obtain ⟨⟨a,ha,b,hb,ab,eq⟩,_⟩ := richL
    subst L
    have use (u : ℝ²) (us : u∈S) (up : u ≠ p) (ul : u ∈ line[ℝ,a,b]) :
        line[ℝ,a,b] ∈ (S.filter (rich S p)).image f := by
      have same := affineSpan_pair_eq_of_mem_of_mem_of_ne ul pl up
      exact mem_image.mpr ⟨u,mem_filter.mpr ⟨us,up.symm,same.symm ▸ (good _ lm).2⟩,same⟩
    by_cases h : a=p
    · exact use b hb (by rintro rfl; exact ab h) (right_mem_affineSpan_pair ..)
    · exact use a ha h (left_mem_affineSpan_pair ..)
  exact (card_le_card cover).trans card_image_le

theorem from_three (η : ℝ) (pos : 0 < η) (t : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ S W : Finset ℝ²,
      N ≤ S.card → W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      η*S.card ≤ W.card → ∀ a b c : ℝ², a∈S → b∈S → c∈S →
      ¬Collinear ℝ ({a,b,c} : Set ℝ²) →
      (∀ p∈W, p∉line[ℝ,a,b] ∧ p∉line[ℝ,b,c] ∧ p∉line[ℝ,c,a] ∧
        line[ℝ,a,p]∈linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ,b,p]∈linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ,c,p]∈linesWithPointsFor 4 (S : Set ℝ²)) →
      (∀ p∈W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η*S.card ≤ A.card ∧
        ∀ L∈A, p∈L ∧ L∈linesWithPointsFor 4 (S : Set ℝ²)) →
      ∃ C ⊆ S, ({a,b,c} : Finset ℝ²) ⊆ C ∧ C.card=3+t ∧ NonCollinearFor 3 (C : Set ℝ²) ∧
        ∃ V ⊆ W, V ⊆ S \ C ∧ (∀ p∈V, ¬onCenterPair C p) ∧
        (∀ p∈V, ∀ q∈C, rich S p q) ∧ ρ*S.card ≤ V.card := by
  classical
  let d := ⌈1/η⌉₊
  have density : 1 ≤ (d:ℝ)*η := (div_le_iff₀ pos).mp (Nat.le_ceil (1/η))
  have hd : 0 < d := by
    by_contra! z
    have zero : d=0 := by omega
    rw [zero] at density
    norm_num at density
  obtain ⟨N,extend⟩ := many_centers d d 3 t hd hd
  let D := (4*d)^t*d
  have Dpos : (0:ℝ)<D := by dsimp [D]; positivity
  refine ⟨1/(D:ℝ),by positivity,N,?_⟩
  intro S W sn ws cap wd a b c hs ht hu tri web lines
  let B : Finset ℝ² := {a,b,c}
  have ab : a≠b := by
    intro h
    exact tri ((collinear_pair ℝ b c).subset (by simp [h]))
  have ac : a≠c := by
    intro h
    exact tri ((collinear_pair ℝ b c).subset (by simp [h]))
  have bc : b≠c := by
    intro h
    exact tri ((collinear_pair ℝ a c).subset (by simp [h]))
  have sz : B.card=3 := by simp [B,ab,ac,bc]
  have bs : B⊆S := insert_subset hs (insert_subset ht (singleton_subset_iff.mpr hu))
  have gp : NonCollinearFor 3 (B : Set ℝ²) := by
    intro X xs xf xn xc
    have xc' : xf.toFinset.card=3 := (Set.ncard_eq_toFinset_card X xf).symm.trans xn
    have equal : xf.toFinset=B := eq_of_subset_of_card_le
      (fun x hx => xs (xf.mem_toFinset.mp hx)) (by omega)
    have es : X = (B : Set ℝ²) := by rw [←equal]; simp
    apply tri
    simpa only [es,B,coe_insert,coe_singleton] using xc
  have wb {p : ℝ²} (pw : p∈W) : p∉B := by
    obtain ⟨l,r,_,_⟩ := web p pw
    intro h
    simp only [B,mem_insert,mem_singleton] at h
    rcases h with h|h|h
    · exact l (h ▸ left_mem_affineSpan_pair ℝ a b)
    · exact l (h ▸ right_mem_affineSpan_pair ℝ a b)
    · exact r (h ▸ right_mem_affineSpan_pair ℝ b c)
  have clean (p : ℝ²) (pw : p∈W) : ¬onCenterPair B p := by
    obtain ⟨l,r,u,_⟩ := web p pw
    rintro ⟨x,hx,y,hy,ne,lies⟩
    simp only [B,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
      first | exact ne rfl | exact l lies | exact r lies | exact u lies |
        exact l (by simpa only [Set.pair_comm] using lies) |
        exact r (by simpa only [Set.pair_comm] using lies) |
        exact u (by simpa only [Set.pair_comm] using lies)
  have complete (p : ℝ²) (pw : p∈W) (q : ℝ²) (qm : q∈B) : rich S p q := by
    refine ⟨fun h => wb pw (h ▸ qm),?_⟩
    obtain ⟨_,_,_,ga,gb,gc⟩ := web p pw
    simp only [B,mem_insert,mem_singleton] at qm
    rcases qm with rfl|rfl|rfl <;> assumption
  let k := ⌈η*(S.card:ℝ)⌉₊
  have scale (u : ℕ) (h : η*(S.card:ℝ) ≤ u) : S.card ≤ d*u := by
    have cmp := mul_le_mul_of_nonneg_right density (Nat.cast_nonneg S.card)
    have other := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d (α:=ℝ))
    exact_mod_cast (show (S.card:ℝ) ≤ (d:ℝ)*u by linarith only [cmp,other])
  obtain ⟨C,cs,cc,sz',gp',V,vw,vs,clear,rich',keep⟩ :=
    extend S B W sn sz bs (fun p pw => mem_sdiff.mpr ⟨ws pw,wb pw⟩) cap gp clean complete
      (scale W.card wd) k (scale k (Nat.le_ceil _))
      (fun p pw => by
        obtain ⟨A,hA,all⟩ := lines p pw
        have hc := line_degree (p:=p) (S:=S) A all
        exact Nat.ceil_le.mpr (hA.trans (by exact_mod_cast hc)))
  refine ⟨C,cs,cc,sz',gp',V,vw,vs,clear,rich',?_⟩
  change S.card ≤ D*V.card at keep
  have realkeep : (S.card:ℝ) ≤ (D:ℝ)*(V.card:ℝ) := by exact_mod_cast keep
  rw [one_div_mul_eq_div]
  exact (div_le_iff₀ Dpos).mpr (by simpa [mul_comm] using realkeep)

end OMA.Erdos101Pencils
#print axioms OMA.Erdos101Pencils.from_three
