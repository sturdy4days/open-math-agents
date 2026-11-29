import RowCriterion
import RowBasis

/-! A basis of the pair equations restricted to the full interpolation
space. All original interpolation equations are retained at every step. -/
namespace GainRows
open Set Finset
variable {I E V:Type*} [AddCommGroup V] [Module ℝ V]

def interpolationSpace (T:Finset E) (ev:I→Module.Dual ℝ V) (x y z:E→I) (t:E→ℝ) :
    Submodule ℝ V := (Submodule.span ℝ (interpRow ev x y z t '' (T:Set E))).dualCoannihilator

theorem interp_mem_iff (T:Finset E) (ev:I→Module.Dual ℝ V) (x y z:E→I) (t:E→ℝ) (v:V) :
    v∈interpolationSpace T ev x y z t ↔ Interpolates T x y z t (fun i=>ev i v) := by
  rw [interpolationSpace,vanish_span]
  constructor
  · intro h e m
    have zero:=h _ ⟨e,m,rfl⟩
    change ev (z e) v-(1-t e)*ev (x e) v-t e*ev (y e) v=0 at zero
    change ev (z e) v=(1-t e)*ev (x e) v+t e*ev (y e) v
    linarith only [zero]
  · rintro h _ ⟨e,m,rfl⟩
    have eq:ev (z e) v=(1-t e)*ev (x e) v+t e*ev (y e) v := h e m
    change ev (z e) v-(1-t e)*ev (x e) v-t e*ev (y e) v=0
    linarith only [eq]

noncomputable def pairIndices (T:Finset E) (x:E→I) : Finset (E×E) := by
  classical
  exact (T.product T).filter (fun ef=>x ef.1=x ef.2)

theorem pairIndices_mem (T:Finset E) (x:E→I) {ef:E×E} :
    ef∈pairIndices T x ↔ ef.1∈T ∧ ef.2∈T ∧ x ef.1=x ef.2 := by
  classical
  simp [pairIndices,and_assoc]

def PairZero (F:Finset (E×E)) (ev:I→Module.Dual ℝ V) (y:E→I) (t:E→ℝ) (v:V) :=
  ∀ef∈F,pairRow ev y t ef.1 ef.2 v=0

theorem compat_iff_pairZero (T:Finset E) (ev:I→Module.Dual ℝ V) (x y z:E→I) (t:E→ℝ) (v:V)
    (interp:Interpolates T x y z t (fun i=>ev i v)) (nz:∀i,ev i v≠0) :
    Compatible T x y z t (fun i=>ev i v) ↔ PairZero (pairIndices T x) ev y t v := by
  rw [pair_iff interp nz]
  constructor
  · intro h ef m
    obtain ⟨he,hf,same⟩:=(pairIndices_mem T x).1 m
    exact sub_eq_zero.mpr (h _ he _ hf same)
  · intro h e he f hf same
    exact sub_eq_zero.mp (h (e,f) ((pairIndices_mem T x).2 ⟨he,hf,same⟩))

theorem determining_pairs [FiniteDimensional ℝ V] (T:Finset E) (ev:I→Module.Dual ℝ V)
    (x y z:E→I) (t:E→ℝ) :
    ∃F⊆pairIndices T x,F.card≤Module.finrank ℝ (interpolationSpace T ev x y z t) ∧
      ∀v:V,Interpolates T x y z t (fun i=>ev i v) →
        (PairZero F ev y t v ↔ PairZero (pairIndices T x) ev y t v) := by
  let K:=interpolationSpace T ev x y z t
  let r (ef:E×E) : Module.Dual ℝ K := (pairRow ev y t ef.1 ef.2).comp K.subtype
  obtain ⟨F,sub,dim,same⟩:=basis_indices (pairIndices T x) r
  refine ⟨F,sub,dim,?_⟩
  intro v interp
  let w:K:=⟨v,(interp_mem_iff T ev x y z t v).2 interp⟩
  have zero (A:Finset (E×E)) :
      PairZero A ev y t v ↔ w∈(Submodule.span ℝ (r '' (A:Set (E×E)))).dualCoannihilator := by
    rw [vanish_span]
    constructor
    · rintro h _ ⟨ef,m,rfl⟩
      exact h ef m
    · intro h ef m
      exact h _ ⟨ef,m,rfl⟩
  rw [zero,zero,same]

/-- Each trial may choose a new label vector, but its interpolation and
nonvanishing conditions use all of the original triples and vertices. -/
theorem restricted_pairs_local [FiniteDimensional ℝ V] (T:Finset E) (ev:I→Module.Dual ℝ V)
    (x y z:E→I) (t:E→ℝ) (D:ℕ) (dimension:Module.finrank ℝ (interpolationSpace T ev x y z t)≤D) :
    Fits T ev x y z t ↔
    ∀F⊆pairIndices T x,F.card≤D → ∃v:V,(∀i,ev i v≠0) ∧
      Interpolates T x y z t (fun i=>ev i v) ∧ PairZero F ev y t v := by
  constructor
  · rintro ⟨v,nz,interp,comp⟩ F sub _
    have zero:=(compat_iff_pairZero T ev x y z t v interp nz).1 comp
    exact ⟨v,nz,interp,fun ef m=>zero ef (sub m)⟩
  · intro localFit
    obtain ⟨F,sub,sz,valid⟩:=determining_pairs T ev x y z t
    obtain ⟨v,nz,interp,small⟩:=localFit F sub (sz.trans dimension)
    exact ⟨v,nz,interp,(compat_iff_pairZero T ev x y z t v interp nz).2 ((valid v interp).1 small)⟩

#print axioms determining_pairs
#print axioms restricted_pairs_local
end GainRows
