import PlaneCriterion
import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1

/-! Fixed-family linear constraints in the exact quantifiers of
DPS0340's registered reduction #46503. -/
namespace GainRows
open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

theorem family_nonvertical {W:Finset ℝ²} {A:Finset (AffineSubspace ℝ ℝ²)}
    (nonvertical:∀L∈A,¬∃p∈W,∃q∈W,p∈L ∧ q∈L ∧ p≠q ∧ p 0=q 0)
    {T:Finset (Triple W)}
    (valid:∀e∈T,e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ,(e.1:ℝ²),(e.2.1:ℝ²)]∈A) :
    ∀e∈T,((e.1:ℝ²) 0)≠((e.2.1:ℝ²) 0) := by
  intro e m eq
  obtain ⟨ne,_,_,line⟩:=valid e m
  exact nonvertical _ line ⟨e.1,e.1.property,e.2.1,e.2.1.property,
    left_mem_affineSpan_pair ..,right_mem_affineSpan_pair ..,fun h=>ne (Subtype.ext h),eq⟩

theorem combination_iff_mem {W:Finset ℝ²} (T:Finset (Triple W))
    (nv:∀e∈T,((e.1:Plane) 0)≠((e.2.1:Plane) 0)) :
    IsCombination T firstCoordRatio ↔ ∀e∈T,(e.2.2:ℝ²)∈line[ℝ,(e.1:ℝ²),(e.2.1:ℝ²)] := by
  constructor
  · intro h e m
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    exact ⟨_,(AffineMap.lineMap_apply_module _ _ _).trans (h e m).symm⟩
  · intro h e m
    obtain ⟨s,hs⟩:=mem_affineSpan_pair_iff_exists_lineMap_eq.mp (h e m)
    rw [AffineMap.lineMap_apply_module] at hs
    exact unique_parameter (nv e m) hs.symm ▸ hs.symm

def RowExtraction : Prop :=
  ∀ C : ℕ, ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
    ∀ W B : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
      B ⊆ W → (B.card : ℝ)^2 ≤ (C : ℝ) * W.card →
      ∀ A : Finset (AffineSubspace ℝ ℝ²), η * (W.card : ℝ)^2 ≤ A.card →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ (∀ q ∈ B, q ∉ L) ∧
          (¬ ∃ p ∈ W, ∃ q ∈ W, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0) ∧
          ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B, ∃ p₄ ∈ W \ B,
            ({p₁, p₂, p₃, p₄} : Finset ℝ²).card = 4 ∧
            p₁ ∈ L ∧ p₂ ∈ L ∧ p₃ ∈ L ∧ p₄ ∈ L ∧
            ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ a₄ b₄ c₄ d₄ : ℝ²,
              ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²) ⊆ B ∧
              ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²).card = 16 ∧
              line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ p₁ ∈ line[ℝ, a₁, b₁] ∧ p₁ ∈ line[ℝ, c₁, d₁] ∧
              line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ p₂ ∈ line[ℝ, a₂, b₂] ∧ p₂ ∈ line[ℝ, c₂, d₂] ∧
              line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ p₃ ∈ line[ℝ, a₃, b₃] ∧ p₃ ∈ line[ℝ, c₃, d₃] ∧
              line[ℝ, a₄, b₄] ≠ line[ℝ, c₄, d₄] ∧ p₄ ∈ line[ℝ, a₄, b₄] ∧ p₄ ∈ line[ℝ, c₄, d₄]) →
        ∃ T : Finset (W × W × W), ExplicitDisjoint T ∧ ρ * (W.card : ℝ)^2 ≤ T.card ∧
          (T : Set (W × W × W)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
          (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
            line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ A) ∧
          (∀e∈T,(e.2.2:ℝ²)∈line[ℝ,(e.1:ℝ²),(e.2.1:ℝ²)]) ∧
          ∀p:W,coord p∉Submodule.span ℝ (actualRows W T)

theorem registered_iff :
    OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1.H2 ↔ RowExtraction := by
  constructor
  · intro original C η hη
    obtain ⟨ρ,pos,N,after⟩:=original C η hη
    refine ⟨ρ,pos,N,?_⟩
    intro W B size five sub scale A card hA
    obtain ⟨T,disj,dense,inj,valid,solution⟩:=after W B size five sub scale A card hA
    have nv:=family_nonvertical (fun L m=>(hA L m).2.2.1) valid
    obtain ⟨geom,rank⟩:=(parameters_iff T nv).1 solution
    exact ⟨T,disj,dense,inj,valid,(combination_iff_mem T nv).1 geom,rank⟩
  · intro criterion C η hη
    obtain ⟨ρ,pos,N,after⟩:=criterion C η hη
    refine ⟨ρ,pos,N,?_⟩
    intro W B size five sub scale A card hA
    obtain ⟨T,disj,dense,inj,valid,geom,rank⟩:=after W B size five sub scale A card hA
    have nv:=family_nonvertical (fun L m=>(hA L m).2.2.1) valid
    exact ⟨T,disj,dense,inj,valid,(parameters_iff T nv).2 ⟨(combination_iff_mem T nv).2 geom,rank⟩⟩

#print axioms registered_iff
end GainRows
