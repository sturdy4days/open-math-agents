import QuinticCount
import FormalConjecturesForMathlib.Geometry.«2d»

/-! Connect slope/intercept counts on quintic graphs with the actual affine subspaces
used by the Formal Conjectures statement of Erdős 101. -/
noncomputable section
namespace QuinticCount
open EuclideanGeometry

def graphPoint (P : ℝ → ℝ) (x : ℝ) : ℝ² := WithLp.toLp 2 ![x,P x]

def graphSet (A : Finset ℝ) (P : ℝ → ℝ) : Set ℝ² := graphPoint P '' (A : Set ℝ)

theorem graphPoint_injective (P : ℝ → ℝ) : Function.Injective (graphPoint P) :=
  fun _ _ eq => congrArg (fun p : ℝ² => p 0) eq

theorem graphSet_ncard (A : Finset ℝ) (P : ℝ → ℝ) : (graphSet A P).ncard = A.card := by
  rw [graphSet, Set.ncard_image_of_injective _ (graphPoint_injective P), Set.ncard_coe_finset]

def slopeLine (l : ℝ × ℝ) : AffineSubspace ℝ ℝ² :=
  let f := fun x => l.1*x + l.2
  line[ℝ, graphPoint f 0, graphPoint f 1]

theorem mem_slopeLine (l : ℝ × ℝ) (p : ℝ²) :
    p ∈ slopeLine l ↔ p 1 = l.1*p 0+l.2 := by
  let f := fun x => l.1*x+l.2
  change p ∈ line[ℝ, graphPoint f 0, graphPoint f 1] ↔ _
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t,h⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at h
    have x : t*(1-0)+0 = p 0 := congrArg (fun q : ℝ² => q 0) h
    have y : t*(f 1-f 0)+f 0 = p 1 := congrArg (fun q : ℝ² => q 1) h
    rw [← x,← y]
    dsimp [f]; ring
  · intro h
    use p 0
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    ext i
    fin_cases i
    · change (p 0)*(1-0)+0=p 0
      ring
    · change (p 0)*(f 1-f 0)+f 0=p 1
      rw [h]; dsimp [f]; ring

theorem slopeLine_injective : Function.Injective slopeLine := by
  intro l k eq
  let f := fun x => l.1*x+l.2
  have inc (x : ℝ) : f x = k.1*x+k.2 := by
    have h : graphPoint f x ∈ slopeLine l := (mem_slopeLine ..).mpr rfl
    exact (mem_slopeLine ..).mp (eq ▸ h)
  exact line_unique (P:=f) (x:=0) (y:=1) (by norm_num) rfl rfl (inc 0) (inc 1)

theorem slope_intersection_card (A : Finset ℝ) (P : ℝ → ℝ) (l : ℝ × ℝ) :
    ((slopeLine l : Set ℝ²) ∩ graphSet A P).ncard = (onLine A P l).card := by
  have eq : (slopeLine l : Set ℝ²) ∩ graphSet A P =
      graphPoint P '' (onLine A P l : Set ℝ) := by
    ext p
    constructor
    · rintro ⟨on, x,hx,rfl⟩
      exact ⟨x,Finset.mem_filter.mpr ⟨hx,(mem_slopeLine ..).mp on⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨hx,on⟩ := Finset.mem_filter.mp hx
      exact ⟨(mem_slopeLine ..).mpr on,x,hx,rfl⟩
  rw [eq, Set.ncard_image_of_injective _ (graphPoint_injective P), Set.ncard_coe_finset]

theorem linesWithPointsFor_graph (A : Finset ℝ) (u v : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    linesWithPointsFor k (graphSet A (graph u v)) =
      slopeLine '' (linesOfSize A u v k : Set (ℝ × ℝ)) := by
  let P := graph u v
  ext L
  constructor
  · rintro ⟨⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,ne,rfl⟩,card⟩
    have xy : x ≠ y := fun e => ne (congrArg _ e)
    let m := (P y-P x)/(y-x)
    let l : ℝ × ℝ := (m,P x-m*x)
    have one : P x=l.1*x+l.2 := by dsimp [l]; ring
    have two : P y=l.1*y+l.2 := by
      dsimp [l,m]
      field_simp [sub_ne_zero.mpr xy.symm]
      ring
    have eq : line[ℝ,graphPoint P x,graphPoint P y] = slopeLine l :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne ((mem_slopeLine ..).mpr one)
        ((mem_slopeLine ..).mpr two) ne
    refine ⟨l,(mem_linesOfSize hk).mpr ?_,eq.symm⟩
    change ((line[ℝ, graphPoint P x, graphPoint P y] : Set ℝ²) ∩ graphSet A P).ncard=k at card
    rwa [eq,slope_intersection_card] at card
  · rintro ⟨l,hl,rfl⟩
    have card : (onLine A P l).card = k := (mem_linesOfSize hk).mp hl
    obtain ⟨x,hx,y,hy,xy⟩ := Finset.one_lt_card.mp (show 1 < (onLine A P l).card by omega)
    obtain ⟨hx,one⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,two⟩ := Finset.mem_filter.mp hy
    have ne := (graphPoint_injective P).ne xy
    refine ⟨⟨graphPoint P x,⟨x,hx,rfl⟩,graphPoint P y,⟨y,hy,rfl⟩,ne,?_⟩,?_⟩
    · exact affineSpan_pair_eq_of_mem_of_mem_of_ne ((mem_slopeLine ..).mpr one)
        ((mem_slopeLine ..).mpr two) ne
    · exact (slope_intersection_card A P l).trans card

theorem linesWithPointsFor_graph_card (A : Finset ℝ) (u v : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    (linesWithPointsFor k (graphSet A (graph u v))).ncard = (linesOfSize A u v k).card := by
  rw [linesWithPointsFor_graph A u v hk, Set.ncard_image_of_injective _ slopeLine_injective,
    Set.ncard_coe_finset]

theorem euclidean_four_lines_bound {A : Finset ℝ} {u v M : ℝ} (bound : ((zeros A u v).card : ℝ) ≤ M) :
    ((linesWithPointsFor 4 (graphSet A (graph u v))).ncard : ℝ) ≤ M/24 := by
  rw [linesWithPointsFor_graph_card A u v (by decide)]
  exact four_lines_bound bound

#print axioms euclidean_four_lines_bound
end QuinticCount
