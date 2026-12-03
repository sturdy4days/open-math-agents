import OMAReductions.R_oeis_a290653_R1

/-!
# A lower bound of nine for arbitrary perfect Euclidean triangle dissections

The Euclidean predicate and conventions are those of the canonical problem.
The proof establishes common edge directions, an affine isometric normalization,
directed endpoint balances and integral lattice anchors. Boundary and interior
incidence counts on the eighth-grid then force at least six upward and three
downward triangles. No coordinate or orientation hypothesis is added.
-/
namespace EquilateralDissection
abbrev ObliquePlane := ℝ × ℝ

/-- Signed side k distinguishes the two orientations. -/
structure Tile where
  a : ℤ
  b : ℤ
  k : ℤ
  deriving DecidableEq, Repr

/-- Oblique-coordinate closed triangle with vertices (a,b), (a+k,b), (a,b+k). -/
def Tile.region (s : Tile) : Set ObliquePlane := fun z =>
  if 0 < s.k then
    (s.a : ℝ) ≤ z.1 ∧ (s.b : ℝ) ≤ z.2 ∧ z.1+z.2 ≤ (s.a+s.b+s.k : ℤ)
  else
    z.1 ≤ (s.a : ℝ) ∧ z.2 ≤ (s.b : ℝ) ∧ (s.a+s.b+s.k : ℤ) ≤ z.1+z.2

def Tile.strict (s : Tile) : Set ObliquePlane := fun z =>
  if 0 < s.k then
    (s.a : ℝ) < z.1 ∧ (s.b : ℝ) < z.2 ∧ z.1+z.2 < (s.a+s.b+s.k : ℤ)
  else
    z.1 < (s.a : ℝ) ∧ z.2 < (s.b : ℝ) ∧ (s.a+s.b+s.k : ℤ) < z.1+z.2

end EquilateralDissection

namespace EquilateralDissection
theorem mem_region (s : Tile) (z : ObliquePlane) : z ∈ s.region ↔
  if 0 < s.k then (s.a : ℝ) ≤ z.1 ∧ (s.b : ℝ) ≤ z.2 ∧ z.1+z.2 ≤ (s.a+s.b+s.k : ℤ)
  else z.1 ≤ (s.a : ℝ) ∧ z.2 ≤ (s.b : ℝ) ∧ (s.a+s.b+s.k : ℤ) ≤ z.1+z.2 := Iff.rfl

theorem mem_strict (s : Tile) (z : ObliquePlane) : z ∈ s.strict ↔
  if 0 < s.k then (s.a : ℝ) < z.1 ∧ (s.b : ℝ) < z.2 ∧ z.1+z.2 < (s.a+s.b+s.k : ℤ)
  else z.1 < (s.a : ℝ) ∧ z.2 < (s.b : ℝ) ∧ (s.a+s.b+s.k : ℤ) < z.1+z.2 := Iff.rfl
end EquilateralDissection

namespace EquilateralDissection
open Set

/-- The three affine supporting directions of the triangular grid. -/
def coord (d : Fin 3) (z : ObliquePlane) : ℝ := ![z.1,z.2,z.1+z.2] d

def anchor (s : Tile) : ObliquePlane := (s.a,s.b)
def away (s : Tile) (d : Fin 3) : ObliquePlane :=
  if d=1 then (s.a,(s.b:ℝ)+s.k) else ((s.a:ℝ)+s.k,s.b)

theorem coord_add (d : Fin 3) (v z : ObliquePlane) : coord d (z+v) = coord d z + coord d v := by
  fin_cases d <;> simp [coord]; ring

theorem coord_away (s : Tile) (d : Fin 3) : coord d (away s d) = coord d (anchor s) + s.k := by
  fin_cases d <;> simp [coord,away,anchor]; ring

private theorem extreme_vertices (s : Tile) (d : Fin 3) :
    anchor s ∈ s.region ∧ away s d ∈ s.region := by
  by_cases hp : 0 < s.k
  · have hk : (0:ℝ) ≤ s.k := by exact_mod_cast hp.le
    by_cases hd : d=1 <;>
      simp only [anchor,away,mem_region,if_pos hp,hd,ite_true,ite_false,
        Int.cast_add] <;> (repeat' apply And.intro) <;> linarith
  · have hk : (s.k:ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hp
    by_cases hd : d=1 <;>
      simp only [anchor,away,mem_region,if_neg hp,hd,ite_true,ite_false,
        Int.cast_add] <;> (repeat' apply And.intro) <;> linarith

theorem coord_bounds (s : Tile) (d : Fin 3) (z : ObliquePlane) (hz : z ∈ s.region) :
    coord d (anchor s) + min 0 (s.k:ℝ) ≤ coord d z ∧
    coord d z ≤ coord d (anchor s) + max 0 (s.k:ℝ) := by
  by_cases hp : 0 < s.k
  · have hk : (0:ℝ) ≤ s.k := by exact_mod_cast hp.le
    simp only [mem_region,if_pos hp,Int.cast_add] at hz
    obtain ⟨ha,hb,hc⟩ := hz
    fin_cases d <;> simp [coord,anchor,min_eq_left hk,max_eq_right hk] <;> constructor <;> linarith
  · have hk : (s.k:ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hp
    simp only [mem_region,if_neg hp,Int.cast_add] at hz
    obtain ⟨ha,hb,hc⟩ := hz
    fin_cases d <;> simp [coord,anchor,min_eq_right hk,max_eq_left hk] <;> constructor <;> linarith

theorem coord_extrema (s : Tile) (d : Fin 3) :
    IsLeast (coord d '' s.region) (coord d (anchor s) + min 0 (s.k:ℝ)) ∧
    IsGreatest (coord d '' s.region) (coord d (anchor s) + max 0 (s.k:ℝ)) := by
  have bounds := coord_bounds s d
  obtain ⟨ha,hb⟩ := extreme_vertices s d
  constructor
  · constructor
    · rcases le_total 0 (s.k:ℝ) with hk|hk
      · exact ⟨anchor s,ha,by simp [min_eq_left hk]⟩
      · exact ⟨away s d,hb,by rw [coord_away,min_eq_right hk]⟩
    · rintro _ ⟨z,hz,rfl⟩
      exact (bounds z hz).1
  · constructor
    · rcases le_total 0 (s.k:ℝ) with hk|hk
      · exact ⟨away s d,hb,by rw [coord_away,max_eq_right hk]⟩
      · exact ⟨anchor s,ha,by simp [max_eq_left hk]⟩
    · rintro _ ⟨z,hz,rfl⟩
      exact (bounds z hz).2

end EquilateralDissection

namespace PerfectGrid

abbrev Point := Fin 3 → ℤ

def total (x : Point) : ℤ := x 0+x 1+x 2

/-- Signed side of a tile expressed in barycentric coordinates whose sum is L. -/
def side (L : ℤ) (c : Point) : ℤ := L-total c

/-- All point coordinates are scaled by eight. The tile anchors are unscaled.
The triangle is defined by three parallel lower (up) or upper (down) cuts. -/
def InTile (L : ℤ) (c x : Point) : Prop :=
  if 0 < side L c then ∀ d, 8*c d ≤ x d else ∀ d, x d ≤ 8*c d

def Inside (L : ℤ) (c x : Point) : Prop :=
  if 0 < side L c then ∀ d, 8*c d < x d else ∀ d, x d < 8*c d

def InOuter (L : ℤ) (x : Point) : Prop := total x = 8*L ∧ ∀ d, 0 ≤ x d

/-- Grid consequences of a perfect dissection of an outer equilateral triangle
of side L with integer anchors. The minimum barycentric coordinate of each tile
is c_d for an up-tile and c_d + side for a down-tile. -/
structure Dissection (n : ℕ) (L : ℤ) (c : Fin n → Point) : Prop where
  outer_pos : 0 < L
  nonzero : ∀ i, side L (c i) ≠ 0
  contained : ∀ i d, 0 ≤ c i d + min 0 (side L (c i))
  cover : ∀ x, InOuter L x → ∃ i, InTile L (c i) x
  disjoint : ∀ i j x, total x=8*L → Inside L (c i) x → Inside L (c j) x → i=j
  perfect : Function.Injective (fun i => side L (c i))

def Noncorner (c : Point) : Prop := ∃ a b : Fin 3, a≠b ∧ 0<c a ∧ 0<c b

end PerfectGrid

namespace PerfectGrid
namespace Corners
variable {n : ℕ} {L : ℤ} {c : Fin n → Point}

structure Axes where
  a : Fin 3
  b : Fin 3
  d : Fin 3
  ab : a ≠ b
  ad : a ≠ d
  bd : b ≠ d

private theorem exhaustive (s : Axes) (i : Fin 3) : i=s.a ∨ i=s.b ∨ i=s.d := by
  obtain ⟨a,b,d,ab,ad,bd⟩ := s
  dsimp
  omega

private theorem axes_total (s : Axes) (x : Point) : total x = x s.a + x s.b + x s.d := by
  obtain ⟨a,b,d,ab,ad,bd⟩ := s
  fin_cases a <;> fin_cases b <;> fin_cases d <;> simp_all [total] <;> omega

def point (s : Axes) (a b d : ℤ) : Point := fun i => if i=s.a then a else if i=s.b then b else d
@[simp] theorem point_a (s : Axes) (a b d : ℤ) : point s a b d s.a = a := by simp [point]
@[simp] theorem point_b (s : Axes) (a b d : ℤ) : point s a b d s.b = b := by simp [point,s.ab.symm]
@[simp] theorem point_d (s : Axes) (a b d : ℤ) : point s a b d s.d = d := by simp [point,s.ad.symm,s.bd.symm]
@[simp] theorem point_total (s : Axes) (a b d : ℤ) : total (point s a b d) = a+b+d := by rw [axes_total s]; simp

private theorem all3 (s : Axes) {P : Fin 3 → Prop} (a : P s.a) (b : P s.b) (d : P s.d) :
    ∀ i, P i := by intro i; rcases exhaustive s i with rfl|rfl|rfl <;> assumption

private theorem nonneg (D : Dissection n L c) (i : Fin n) (j : Fin 3) : 0 ≤ c i j := by
  have h := D.contained i j
  have m := min_le_left 0 (side L (c i))
  omega

/-- An actual tile contains a strict sample having all coordinates positive. -/
private theorem inner (D : Dissection n L c) (i : Fin n) :
    ∃ x, total x=8*L ∧ (∀ d, 0 < x d) ∧ Inside L (c i) x := by
  let k := side L (c i)
  let x : Point := fun j => 8*c i j + (if j=0 then 2*k else 3*k)
  have hk : k=L-total (c i) := rfl
  have nz : k≠0 := D.nonzero i
  have htot : total x=8*L := by simp [x,total,k,side]; ring
  refine ⟨x,htot,?_,?_⟩
  · intro d
    have cc := D.contained i d
    change 0 ≤ c i d + min 0 k at cc
    by_cases h : 0 < k
    · rw [min_eq_left h.le] at cc
      simp only [x]; split <;> omega
    · rw [min_eq_right (le_of_not_gt h)] at cc
      simp only [x]; split <;> omega
  · change (if 0<k then _ else _)
    by_cases h : 0<k
    · rw [if_pos h]; intro d; simp only [x]; split <;> omega
    · rw [if_neg h]; intro d; simp only [x]; split <;> omega

private theorem not_whole (D : Dissection n L c) (hn : 2 ≤ n) (i : Fin n) :
    ¬ (∀ d, c i d=0) := by
  intro z
  have ku : 0<side L (c i) := by simpa [side,total,z] using D.outer_pos
  have all (j : Fin n) : i=j := by
    obtain ⟨x,ht,hp,hi⟩ := inner D j
    apply D.disjoint i j x ht _ hi
    simpa only [Inside,if_pos ku,z,mul_zero] using hp
  let j : Fin n := ⟨0,by omega⟩
  let j' : Fin n := ⟨1,by omega⟩
  have e := congrArg Fin.val ((all j).symm.trans (all j'))
  change (0:ℕ)=1 at e
  omega

def Corner (c : Fin n → Point) (L : ℤ) (j : Fin 3) (i : Fin n) : Prop :=
  0<side L (c i) ∧ ∀ k, k≠j → c i k=0

private theorem corner_shape (s : Axes) {i : Fin n} (hc : Corner c L s.a i) :
    side L (c i) = L-c i s.a := by
  simp [side,axes_total s (c i), hc.2 _ s.ab.symm,hc.2 _ s.ad.symm]

theorem corner_pos (D : Dissection n L c) (hn : 2≤n) {i : Fin n} {j : Fin 3}
    (hc : Corner c L j i) : 0<c i j := by
  by_contra! h
  have nc := nonneg D i j
  exact not_whole D hn i (fun k => by by_cases e : k=j; subst k; omega; exact hc.2 _ e)

private theorem boundary_cover (D : Dissection n L c) (s : Axes) (A B : ℤ)
    (ha : 0≤A) (hb : 0≤B) (ht : A+B=8*L) (bad : B%8≠0) :
    ∃ i, 0<side L (c i) ∧ 8*c i s.a ≤ A ∧ 8*c i s.b ≤ B ∧ c i s.d=0 := by
  let x := point s A B 0
  have ho : InOuter L x := ⟨by simpa [x] using ht,
    all3 s (by simpa [x] using ha) (by simpa [x] using hb) (by simp [x])⟩
  obtain ⟨i,hi⟩ := D.cover x ho
  by_cases hp : 0<side L (c i)
  · rw [InTile,if_pos hp] at hi
    have ax := hi s.a; have bx := hi s.b; have dx := hi s.d
    simp [x] at ax bx dx
    exact ⟨i,hp,ax,bx,by have h := nonneg D i s.d; omega⟩
  · rw [InTile,if_neg hp] at hi
    have ax := hi s.a; have bx := hi s.b
    simp only [x,point_a,point_b] at ax bx
    have q := D.contained i s.d
    rw [min_eq_right (le_of_not_gt hp),side,axes_total s (c i)] at q
    omega

theorem corner_exists (D : Dissection n L c) (s : Axes) : ∃ i, Corner c L s.a i := by
  have h := D.outer_pos
  obtain ⟨i,up,_,hb,hd⟩ := boundary_cover D s (8*L-1) 1 (by omega) (by decide) (by omega) (by decide)
  have hnn := nonneg D i s.b
  refine ⟨i,up,?_⟩
  intro j hj
  rcases exhaustive s j with e|rfl|rfl
  · exact (hj e).elim
  · omega
  · exact hd

theorem corner_unique (D : Dissection n L c) (s : Axes) {i j : Fin n}
    (hi : Corner c L s.a i) (hj : Corner c L s.a j) : i=j := by
  let x := point s (8*L-2) 1 1
  have inside {v : Fin n} (h : Corner c L s.a v) : Inside L (c v) x := by
    rw [Inside,if_pos h.1]
    refine all3 s (P := fun d => 8*c v d < x d) ?_ ?_ ?_
    · have hh := h.1; rw [corner_shape s h] at hh
      simp [x]; omega
    · simp [x,h.2 _ s.ab.symm]
    · simp [x,h.2 _ s.ad.symm]
  exact D.disjoint i j x (by simp [x]; omega) (inside hi) (inside hj)


def Axes.swap (s : Axes) : Axes := ⟨s.b,s.a,s.d,s.ab.symm,s.bd,s.ad⟩
def Axes.flip (s : Axes) : Axes := ⟨s.a,s.d,s.b,s.ad,s.ab,s.bd.symm⟩
def Axes.rot (s : Axes) : Axes := ⟨s.b,s.d,s.a,s.bd,s.ab.symm,s.ad.symm⟩

theorem distinct_corner (D : Dissection n L c) (hn : 2≤n)
    {e f : Fin 3} (ef : e≠f) {i j : Fin n} (hi : Corner c L e i) (hj : Corner c L f j) : i≠j := by
  rintro rfl
  have a := corner_pos D hn hi
  have b := hj.2 _ ef
  omega

theorem side_pair (D : Dissection n L c) (hn : 2≤n) (s : Axes) {i j : Fin n}
    (hi : Corner c L s.a i) (hj : Corner c L s.b j) :
    side L (c i)+side L (c j) ≤ L := by
  by_contra! bad
  have si := corner_shape s hi
  have sj := corner_shape s.swap hj
  change side L (c j)=L-c j s.b at sj
  let x := point s (8*c i s.a+1) (8*(L-c i s.a)-2) 1
  have insideI : Inside L (c i) x := by
    rw [Inside,if_pos hi.1]
    refine all3 s (P := fun d => 8*c i d < x d) ?_ ?_ ?_
    · simp [x]
    · simp [x,hi.2 _ s.ab.symm]
      have k := hi.1
      omega
    · simp [x,hi.2 _ s.ad.symm]
  have insideJ : Inside L (c j) x := by
    rw [Inside,if_pos hj.1]
    refine all3 s (P := fun d => 8*c j d < x d) ?_ ?_ ?_
    · simp [x,hj.2 _ s.ab]
      have k := nonneg D i s.a
      omega
    · simp [x]; omega
    · simp [x,hj.2 _ s.bd.symm]
  apply distinct_corner D hn s.ab hi hj
  exact D.disjoint i j x (by simp [x]; ring) insideI insideJ

/-- The open portion of a boundary edge between two corner tiles contains
a noncorner upward tile. Its two coordinates along that edge are positive. -/
theorem gap (D : Dissection n L c) (hn : 2≤n) (s : Axes) {i j : Fin n}
    (hi : Corner c L s.a i) (hj : Corner c L s.b j) (hg : side L (c i)+side L (c j)<L) :
    ∃ v, 0<side L (c v) ∧ 0<c v s.a ∧ 0<c v s.b ∧ c v s.d=0 := by
  have si := corner_shape s hi
  have sj := corner_shape s.swap hj
  change side L (c j)=L-c j s.b at sj
  have ci := corner_pos D hn hi
  have ki := hi.1
  obtain ⟨v,up,va,vb,vd⟩ := boundary_cover D s (8*c i s.a-1) (8*side L (c i)+1)
    (by omega) (by omega) (by omega) (by omega)
  have neI : v≠i := by rintro rfl; omega
  have neJ : v≠j := by rintro rfl; omega
  refine ⟨v,up,?_,?_,vd⟩
  · by_contra! hh
    have nn := nonneg D v s.a
    apply neJ
    apply corner_unique D s.swap _ hj
    refine ⟨up,?_⟩
    intro g gg
    change g≠s.b at gg
    rcases exhaustive s g with rfl|h|rfl
    · omega
    · exact (gg h).elim
    · exact vd
  · by_contra! hh
    have nn := nonneg D v s.b
    apply neI
    apply corner_unique D s _ hi
    refine ⟨up,?_⟩
    intro g gg
    rcases exhaustive s g with h|rfl|rfl
    · exact (gg h).elim
    · omega
    · exact vd

private theorem five_small (D : Dissection n L c) (hn : 2≤n) (s : Axes) {i j k : Fin n}
    (hi : Corner c L s.a i) (hj : Corner c L s.b j) (hk : Corner c L s.d k)
    (smj : side L (c i)<side L (c j)) (smk : side L (c i)<side L (c k)) :
    5 ≤ (Finset.univ.filter fun v => 0<side L (c v)).card ∧
    ∃ v, 0<side L (c v) ∧ Noncorner (c v) := by
  have upper := side_pair D hn s.rot hj hk
  obtain ⟨l,lu,la,lb,ld⟩ := gap D hn s hi hj (by omega)
  obtain ⟨m,mu,ma,md,mb⟩ := gap D hn s.flip hi hk (by omega)
  change 0<c m s.a at ma
  change 0<c m s.d at md
  change c m s.b=0 at mb
  refine ⟨?_,⟨l,lu,s.a,s.b,s.ab,la,lb⟩⟩
  let U := Finset.univ.filter fun v => 0<side L (c v)
  have sub : ({i,j,k,l,m} : Finset (Fin n)) ⊆ U := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl <;> simp [U,hi.1,hj.1,hk.1,lu,mu]
  have pos_ne {v w : Fin n} {e : Fin 3} (hp : 0<c v e) (hz : c w e=0) : v≠w := by
    rintro rfl; omega
  have il := (pos_ne lb (hi.2 _ s.ab.symm)).symm
  have im := (pos_ne md (hi.2 _ s.ad.symm)).symm
  have jl := (pos_ne la (hj.2 _ s.ab)).symm
  have jm := (pos_ne ma (hj.2 _ s.ab)).symm
  have kl := (pos_ne la (hk.2 _ s.ad)).symm
  have km := (pos_ne ma (hk.2 _ s.ad)).symm
  have lm := pos_ne lb mb
  have card : ({i,j,k,l,m}:Finset (Fin n)).card=5 := by
    simp [distinct_corner D hn s.ab hi hj,distinct_corner D hn s.ad hi hk,
      distinct_corner D hn s.bd hj hk,il,im,jl,jm,kl,km,lm]
  exact card ▸ Finset.card_le_card sub

/-- The three distinct corner sizes leave nonempty gaps on at least two
outer edges. Thus any nontrivial perfect grid dissection contains at least
five upward tiles, including one away from the corners. -/
theorem five_up_and_noncorner (D : Dissection n L c) (hn : 2≤n) :
    5 ≤ (Finset.univ.filter fun v => 0<side L (c v)).card ∧
    ∃ v, 0<side L (c v) ∧ Noncorner (c v) := by
  let s : Axes := ⟨0,1,2,by decide,by decide,by decide⟩
  obtain ⟨i,hi⟩ := corner_exists D s
  obtain ⟨j,hj⟩ := corner_exists D s.rot
  obtain ⟨k,hk⟩ := corner_exists D s.rot.rot
  change Corner c L s.b j at hj
  change Corner c L s.d k at hk
  have ij : side L (c i) ≠ side L (c j) := fun e => distinct_corner D hn s.ab hi hj (D.perfect e)
  have ik : side L (c i) ≠ side L (c k) := fun e => distinct_corner D hn s.ad hi hk (D.perfect e)
  have jk : side L (c j) ≠ side L (c k) := fun e => distinct_corner D hn s.bd hj hk (D.perfect e)
  by_cases a : side L (c i)<side L (c j)
  · by_cases b : side L (c i)<side L (c k)
    · exact five_small D hn s hi hj hk a b
    · exact five_small D hn s.rot.rot hk hi hj (by omega) (by omega)
  · by_cases b : side L (c j)<side L (c k)
    · exact five_small D hn s.rot hj hk hi b (by omega)
    · exact five_small D hn s.rot.rot hk hi hj (by omega) (by omega)

end Corners
end PerfectGrid

namespace PerfectGrid
open EquilateralDissection Set

def cuts (L : ℤ) (s : Tile) : Point := ![s.a,s.b,L-s.a-s.b-s.k]

@[simp] theorem cuts_side (L : ℤ) (s : Tile) : side L (cuts L s) = s.k := by
  simp [side,total,cuts]; ring

noncomputable def sample (x : Point) : ObliquePlane := ((x 0 : ℝ)/8,(x 1 : ℝ)/8)

private theorem sample_mem (L : ℤ) (s : Tile) (x : Point) (hs : total x=8*L)
    (h : sample x ∈ s.region) : InTile L (cuts L s) x := by
  have sum : x 0+x 1+x 2=8*L := hs
  rw [mem_region] at h
  simp only [InTile,cuts_side]
  by_cases hp : 0<s.k
  · rw [if_pos hp] at h ⊢
    obtain ⟨hx,hy,hxy⟩ := h
    change (s.a:ℝ) ≤ (x 0:ℝ)/8 at hx
    change (s.b:ℝ) ≤ (x 1:ℝ)/8 at hy
    change (x 0:ℝ)/8 + (x 1:ℝ)/8 ≤ ((s.a+s.b+s.k:ℤ):ℝ) at hxy
    have ha : 8*s.a ≤ x 0 := by exact_mod_cast (show 8*(s.a:ℝ) ≤ (x 0:ℝ) by linarith)
    have hb : 8*s.b ≤ x 1 := by exact_mod_cast (show 8*(s.b:ℝ) ≤ (x 1:ℝ) by linarith)
    have hd : x 0+x 1≤8*(s.a+s.b+s.k) := by
      exact_mod_cast (show (x 0:ℝ)+(x 1:ℝ)≤8*((s.a+s.b+s.k:ℤ):ℝ) by linarith)
    intro d
    fin_cases d <;> simp [cuts] <;> omega
  · rw [if_neg hp] at h ⊢
    obtain ⟨hx,hy,hxy⟩ := h
    change (x 0:ℝ)/8 ≤ (s.a:ℝ) at hx
    change (x 1:ℝ)/8 ≤ (s.b:ℝ) at hy
    change ((s.a+s.b+s.k:ℤ):ℝ) ≤ (x 0:ℝ)/8 + (x 1:ℝ)/8 at hxy
    have ha : x 0 ≤ 8*s.a := by exact_mod_cast (show (x 0:ℝ) ≤ 8*(s.a:ℝ) by linarith)
    have hb : x 1 ≤ 8*s.b := by exact_mod_cast (show (x 1:ℝ) ≤ 8*(s.b:ℝ) by linarith)
    have hd : 8*(s.a+s.b+s.k) ≤ x 0+x 1 := by
      exact_mod_cast (show 8*((s.a+s.b+s.k:ℤ):ℝ)≤(x 0:ℝ)+(x 1:ℝ) by linarith)
    intro d
    fin_cases d <;> simp [cuts] <;> omega

private theorem strict_open (s : Tile) : IsOpen s.strict := by
  by_cases hp : 0 < s.k
  · have eqn : s.strict = {z:ObliquePlane | (s.a:ℝ)<z.1} ∩
        ({z:ObliquePlane | (s.b:ℝ)<z.2} ∩ {z:ObliquePlane | z.1+z.2 < (s.a+s.b+s.k:ℤ)}) := by
      ext z; rw [mem_strict,if_pos hp]; rfl
    rw [eqn]
    exact (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
  · have eqn : s.strict = {z:ObliquePlane | z.1<(s.a:ℝ)} ∩
        ({z:ObliquePlane | z.2<(s.b:ℝ)} ∩ {z:ObliquePlane | ((s.a+s.b+s.k:ℤ):ℝ) < z.1+z.2}) := by
      ext z; rw [mem_strict,if_neg hp]; rfl
    rw [eqn]
    exact (isOpen_lt continuous_fst continuous_const).inter ((isOpen_lt continuous_snd continuous_const).inter
      (isOpen_lt continuous_const (continuous_fst.add continuous_snd)))

theorem of_strict (s : Tile) : s.strict ⊆ interior s.region := by
  apply interior_maximal _ (strict_open s)
  intro z hz
  rw [mem_strict] at hz
  rw [mem_region]
  split_ifs at hz ⊢ <;> exact ⟨hz.1.le,hz.2.1.le,hz.2.2.le⟩

private theorem sample_int (L : ℤ) (s : Tile) (x : Point) (hs : total x=8*L)
    (h : Inside L (cuts L s) x) : sample x ∈ interior s.region := by
  apply of_strict
  rw [mem_strict]; simp only [Inside,cuts_side] at h
  have sum : x 0+x 1+x 2=8*L := hs
  by_cases hp : 0 < s.k
  · rw [if_pos hp] at h ⊢
    have ha : 8*s.a<x 0 := by simpa [cuts] using h 0
    have hb : 8*s.b<x 1 := by simpa [cuts] using h 1
    have hd : 8*(L-s.a-s.b-s.k)<x 2 := by simpa [cuts] using h 2
    have hc : x 0+x 1<8*(s.a+s.b+s.k) := by omega
    have h1 : 8*(s.a:ℝ)<(x 0:ℝ) := by exact_mod_cast ha
    have h2 : 8*(s.b:ℝ)<(x 1:ℝ) := by exact_mod_cast hb
    have h3 : (x 0:ℝ)+(x 1:ℝ)<8*((s.a+s.b+s.k:ℤ):ℝ) := by exact_mod_cast hc
    dsimp only [sample]; exact ⟨by linarith,by linarith,by linarith⟩
  · rw [if_neg hp] at h ⊢
    have ha : x 0<8*s.a := by simpa [cuts] using h 0
    have hb : x 1<8*s.b := by simpa [cuts] using h 1
    have hd : x 2<8*(L-s.a-s.b-s.k) := by simpa [cuts] using h 2
    have hc : 8*(s.a+s.b+s.k)<x 0+x 1 := by omega
    have h1 : (x 0:ℝ)<8*(s.a:ℝ) := by exact_mod_cast ha
    have h2 : (x 1:ℝ)<8*(s.b:ℝ) := by exact_mod_cast hb
    have h3 : 8*((s.a+s.b+s.k:ℤ):ℝ)<(x 0:ℝ)+(x 1:ℝ) := by exact_mod_cast hc
    dsimp only [sample]; exact ⟨by linarith,by linarith,by linarith⟩


private theorem outer_mem {L : ℤ} (hL : 0 < L) (z : ObliquePlane) :
    z ∈ (⟨0,0,L⟩ : Tile).region ↔ 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1+z.2 ≤ (L:ℝ) := by
  rw [mem_region]; simp [hL]

/-- Equal signed sizes are precisely the translates of these grid triangles. -/
theorem translate_of_side (s t : Tile) (hk : s.k=t.k) :
    ∃ v : ObliquePlane, t.region = (fun z => z+v) '' s.region := by
  let v : ObliquePlane := ((t.a:ℝ)-s.a,(t.b:ℝ)-s.b)
  have hiff (z : ObliquePlane) : z ∈ s.region ↔ z+v ∈ t.region := by
    rw [mem_region,mem_region,hk]
    split_ifs <;> simp only [v,Prod.fst_add,Prod.snd_add,Int.cast_add] <;> constructor <;>
      rintro ⟨a,b,d⟩ <;> exact ⟨by linarith,by linarith,by linarith⟩
  refine ⟨v,Set.ext fun z => ?_⟩
  constructor
  · intro h
    exact ⟨z-v,(hiff (z-v)).2 (by simpa using h),sub_add_cancel z v⟩
  · rintro ⟨q,hq,rfl⟩
    exact (hiff q).1 hq

/-- Pass from an ordinary, translation-perfect oblique-coordinate tiling to
the finite test lattice. The original tiling covers every real point. -/
theorem grid_of_regions {n : ℕ} {L : ℤ} (hL : 0 < L) (s : Fin n → Tile)
    (hsize : ∀ i, (s i).k ≠ 0)
    (hcover : (⋃ i, (s i).region) = (⟨0,0,L⟩ : Tile).region)
    (hdis : ∀ i j, i≠j → Disjoint (interior (s i).region) (interior (s j).region))
    (hperf : ∀ i j, i≠j → ∀ v : ObliquePlane, (s j).region ≠ (fun z => z+v) '' (s i).region) :
    Dissection n L (fun i => cuts L (s i)) := by
  have nested (i : Fin n) (z : ObliquePlane) (hz : z ∈ (s i).region) :
      0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1+z.2 ≤ (L:ℝ) := by
    apply (outer_mem hL z).1
    rw [← hcover]
    exact Set.mem_iUnion.mpr ⟨i,hz⟩
  refine ⟨hL, by simpa using hsize, ?_, ?_, ?_, ?_⟩
  · intro i d
    let t := s i
    obtain ⟨px,hx,ex⟩ := (coord_extrema t 0).1.1
    obtain ⟨py,hy,ey⟩ := (coord_extrema t 1).1.1
    obtain ⟨ps,hs,es⟩ := (coord_extrema t 2).2.1
    have mx := (nested i px hx).1
    have my := (nested i py hy).2.1
    have ms := (nested i ps hs).2.2
    simp [coord,anchor] at ex ey es
    have xbound : 0 ≤ t.a+min 0 t.k := by
      exact_mod_cast (show 0 ≤ (t.a:ℝ)+min 0 (t.k:ℝ) by linarith)
    have ybound : 0 ≤ t.b+min 0 t.k := by
      exact_mod_cast (show 0 ≤ (t.b:ℝ)+min 0 (t.k:ℝ) by linarith)
    have sbound : t.a+t.b+max 0 t.k ≤ L := by
      exact_mod_cast (show (t.a:ℝ)+t.b+max 0 (t.k:ℝ) ≤ L by linarith)
    have both : min 0 t.k+max 0 t.k=t.k := by simp
    change 0 ≤ cuts L t d+min 0 (side L (cuts L t))
    rw [cuts_side]
    fin_cases d <;> simp [cuts] <;> omega
  · intro p ho
    obtain ⟨sum,pos⟩ := ho
    have hx : 0 ≤ (p 0:ℝ) := by exact_mod_cast pos 0
    have hy : 0 ≤ (p 1:ℝ) := by exact_mod_cast pos 1
    have hs : (p 0:ℝ)+(p 1:ℝ)≤8*L := by
      change p 0+p 1+p 2=8*L at sum
      have hp := pos 2
      exact_mod_cast (show p 0+p 1≤8*L by omega)
    have h : sample p ∈ (⟨0,0,L⟩:Tile).region := by
      apply (outer_mem hL _).2
      dsimp [sample]
      exact ⟨by linarith,by linarith,by linarith⟩
    rw [← hcover] at h
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    exact ⟨i,sample_mem _ _ _ sum hi⟩
  · intro i j x hx hi hj
    by_contra hij
    exact Set.disjoint_left.mp (hdis i j hij) (sample_int _ _ _ hx hi) (sample_int _ _ _ hx hj)
  · intro i j h
    by_contra hij
    obtain ⟨v,hv⟩ := translate_of_side (s i) (s j) (by simpa only [cuts_side] using h)
    exact hperf i j hij v hv
end PerfectGrid

namespace PerfectGrid
namespace Incidence
open PerfectGrid.Corners
variable {n : ℕ} {L : ℤ} {c : Fin n → Point}

theorem cases_axes (s : Axes) (j : Fin 3) : j=s.a ∨ j=s.b ∨ j=s.d := by
  obtain ⟨a,b,d,hab,had,hbd⟩ := s; dsimp; omega

theorem by_axes (s : Axes) {P : Fin 3 → Prop} (a : P s.a) (b : P s.b) (d : P s.d) :
    ∀ j, P j := by intro j; rcases cases_axes s j with rfl|rfl|rfl <;> assumption

theorem side_axes (s : Axes) (p : Point) : side L p = L-(p s.a+p s.b+p s.d) := by
  obtain ⟨a,b,d,hab,had,hbd⟩ := s
  fin_cases a <;> fin_cases b <;> fin_cases d <;> simp_all [total,side] <;> omega

/-- A down tile whose vertex is on the outer side with coordinate b=0. -/
def Hits (i : Fin n) (b : Fin 3) (L : ℤ) (c : Fin n → Point) := c i b = -side L (c i)

/-- A boundary vertex of a positive tile forces a downward tile touching
that same boundary at exactly that vertex. -/
theorem neighbor (D : Dissection n L c) (s : Axes) (i : Fin n)
    (u : 0<side L (c i)) (ha : 0<c i s.a) (hb : c i s.b=0) :
    ∃ j, side L (c j)<0 ∧ Hits j s.b L c ∧ c j s.a=c i s.a ∧
      c j s.d=c i s.d+side L (c i) := by
  let k := side L (c i)
  have si := side_axes (L:=L) s (c i)
  rw [hb] at si
  change k = _ at si
  change 0<k at u
  let x := point s (8*c i s.a-2) 4 (8*(c i s.d+k)-2)
  let m := point s (8*c i s.a+1) 1 (8*(c i s.d+k)-2)
  have cd := D.contained i s.d
  change 0≤c i s.d+min 0 k at cd
  rw [min_eq_left u.le,add_zero] at cd
  have tx : total x=8*L := by simp [x]; omega
  have tm : total m=8*L := by simp [m]; omega
  obtain ⟨j,hj⟩ := D.cover x ⟨tx,by_axes s (by simp [x]; omega) (by simp [x]) (by simp [x]; omega)⟩
  have hm : Inside L (c i) m := by
    rw [Inside,if_pos u]
    refine by_axes s (P:=fun g => 8*c i g < m g) ?_ ?_ ?_
    · simp [m]
    · simp [m,hb]
    · simp [m]; omega
  have down : side L (c j)<0 := by
    by_contra! h
    have up := lt_of_le_of_ne h (D.nonzero j).symm
    rw [InTile,if_pos up] at hj
    have ja := hj s.a; have jb := hj s.b; have jd := hj s.d
    simp [x] at ja jb jd
    have hmj : Inside L (c j) m := by
      rw [Inside,if_pos up]
      refine by_axes s (P:=fun g => 8*c j g < m g) ?_ ?_ ?_
      · simp [m]; omega
      · simp [m]; omega
      · simp [m]; omega
    have eq := D.disjoint j i m tm hmj hm
    subst j
    omega
  rw [InTile,if_neg (not_lt_of_gt down)] at hj
  have ja := hj s.a; have jd := hj s.d
  simp [x] at ja jd
  have cb := D.contained j s.b
  rw [min_eq_right down.le] at cb
  have sj := side_axes (L:=L) s (c j)
  exact ⟨j,down,by unfold Hits; omega,by omega,by omega⟩

/-- A noncorner up tile on a boundary edge gives two distinct down tiles
touching the edge, one at each of its two endpoints. -/
theorem two_hits (D : Dissection n L c) (s : Axes) (i : Fin n)
    (u : 0<side L (c i)) (ha : 0<c i s.a) (hb : c i s.b=0) (hd : 0<c i s.d) :
    ∃ j k, side L (c j)<0 ∧ side L (c k)<0 ∧ Hits j s.b L c ∧ Hits k s.b L c ∧ j≠k := by
  obtain ⟨j,jd,jhit,ja,_⟩ := neighbor D s i u ha hb
  let t : Axes := ⟨s.d,s.b,s.a,s.bd.symm,s.ad.symm,s.ab.symm⟩
  obtain ⟨k,kd,khit,_,ka⟩ := neighbor D t i u hd hb
  change c k s.a=c i s.a+side L (c i) at ka
  refine ⟨j,k,jd,kd,jhit,khit,?_⟩
  rintro rfl
  omega

/-- A down tile that touches all three boundary edges has side magnitude
L/2. It cannot coexist with a corner tile of larger side. -/
theorem central (D : Dissection n L c) (s : Axes) (v i : Fin n) (neg : side L (c v)<0)
    (all : ∀ g, Hits v g L c) (hc : Corner c L s.a i) : 2*side L (c i) ≤ L := by
  let t := -side L (c v)
  have atc (g) : c v g=t := all g
  have st := side_axes (L:=L) s (c v)
  rw [atc s.a,atc s.b,atc s.d] at st
  have pos : 0<t := neg_pos.mpr neg
  have twice : L=2*t := by dsimp [t] at st ⊢; omega
  have si := side_axes (L:=L) s (c i)
  rw [hc.2 _ s.ab.symm,hc.2 _ s.ad.symm] at si
  by_contra! h
  let x := point s (8*t-2) 4 (8*t-2)
  have hi : Inside L (c i) x := by
    rw [Inside,if_pos hc.1]
    refine by_axes s (P:=fun g => 8*c i g < x g) ?_ ?_ ?_
    · simp [x]; omega
    · simp [x,hc.2 _ s.ab.symm]
    · simp [x,hc.2 _ s.ad.symm]; omega
  have hv : Inside L (c v) x := by
    rw [Inside,if_neg (not_lt_of_gt neg)]
    refine by_axes s (P:=fun g => x g < 8*c v g) ?_ ?_ ?_
    · simp [x,atc]
    · simp [x,atc]; omega
    · simp [x,atc]
  have e := D.disjoint v i x (by simp [x]; omega) hv hi
  subst v
  exact (not_lt_of_gt hc.1) neg

end Incidence
end PerfectGrid

namespace PerfectGrid
open PerfectGrid.Corners PerfectGrid.Incidence Finset
variable {n : ℕ} {L : ℤ} {c : Fin n → Point}

private def upSet (L : ℤ) (c : Fin n → Point) := univ.filter fun v => 0<side L (c v)
private def downSet (L : ℤ) (c : Fin n → Point) := univ.filter fun v => side L (c v)<0

private theorem counts : (upSet L c).card + (downSet L c).card ≤ n := by
  have sep : Disjoint (upSet L c) (downSet L c) := by
    apply Finset.disjoint_left.mpr
    intro v ha hb
    simp [upSet] at ha
    simp [downSet] at hb
    omega
  simpa only [card_union_of_disjoint sep,Fintype.card_fin] using
    card_le_univ (upSet L c ∪ downSet L c)

/-- If there are at most two down tiles, any down tile is among a specified
pair of distinct ones. -/
private theorem exhaust_down (small : (downSet L c).card ≤ 2) {a b v : Fin n}
    (da : side L (c a)<0) (db : side L (c b)<0) (dv : side L (c v)<0) (ab : a≠b) : v=a ∨ v=b := by
  by_contra! h
  have hs : ({v,a,b}:Finset (Fin n)) ⊆ downSet L c := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl <;> simp [downSet,da,db,dv]
  have hcard := card_le_card hs
  simp [h.1,h.2,ab] at hcard
  omega

private theorem down_smallest (D : Dissection n L c) (hn : 2≤n) (s : Axes) {i j k : Fin n}
    (ci : Corner c L s.a i) (cj : Corner c L s.b j) (ck : Corner c L s.d k)
    (smj : side L (c i)<side L (c j)) (smk : side L (c i)<side L (c k)) : 3 ≤ (downSet L c).card := by
  by_contra! small
  have atMost : (downSet L c).card ≤ 2 := by omega
  have jk := side_pair D hn s.rot cj ck
  have gapAB : side L (c i)+side L (c j)<L := by omega
  have gapAD : side L (c i)+side L (c k)<L := by omega
  obtain ⟨l,lu,la,lb,ld⟩ := gap D hn s ci cj gapAB
  obtain ⟨m,mu,ma,md,mb⟩ := gap D hn s.flip ci ck gapAD
  obtain ⟨d,e,dn,en,hd,he,de⟩ := two_hits D s.flip l lu la ld lb
  obtain ⟨b,b',bn,bn',hb,hb',bb⟩ := two_hits D s m mu ma mb md
  obtain ⟨v,vn,hv,_,_⟩ := neighbor D s.swap j cj.1 (corner_pos D hn cj) (cj.2 _ s.ab)
  have hvd : Hits v s.d L c := by
    rcases exhaust_down atMost dn en vn de with rfl|rfl <;> assumption
  have hvb : Hits v s.b L c := by
    rcases exhaust_down atMost bn bn' vn bb with rfl|rfl <;> assumption
  have hvc := by_axes s (P:=fun g => Hits v g L c) hv hvb hvd
  have jj := central D s.rot v j vn hvc cj
  have kk := central D s.rot.rot v k vn hvc ck
  have diff : side L (c j) ≠ side L (c k) :=
    fun e => distinct_corner D hn s.bd cj ck (D.perfect e)
  obtain ⟨p,pu,pb,pd,pa⟩ := gap D hn s.rot cj ck (by omega)
  obtain ⟨z,z',zn,zn',za,za',zz⟩ := two_hits D s.swap p pu pb pa pd
  have touchAll {w : Fin n} (wn : side L (c w)<0) : ∀ g, Hits w g L c := by
    refine by_axes s (P:=fun g => Hits w g L c) ?_ ?_ ?_
    · rcases exhaust_down atMost zn zn' wn zz with rfl|rfl <;> assumption
    · rcases exhaust_down atMost bn bn' wn bb with rfl|rfl <;> assumption
    · rcases exhaust_down atMost dn en wn de with rfl|rfl <;> assumption
  have half {w : Fin n} (wn : side L (c w)<0) : 2*side L (c w) = -L := by
    have shape := side_axes (L:=L) s (c w)
    have touch (g) : c w g = -side L (c w) := touchAll wn g
    rw [touch s.a,touch s.b,touch s.d] at shape
    omega
  have dd := half dn
  have ee := half en
  exact de (D.perfect (show side L (c d)=side L (c e) by omega))

/-- In a nontrivial perfect grid dissection at least three tiles point down.
Two downward tiles could not serve all three gaps: each would have to touch
all three boundary edges and thus both would have side magnitude L/2. -/
theorem three_down_grid (D : Dissection n L c) (hn : 2≤n) :
    3 ≤ (Finset.univ.filter fun i => side L (c i)<0).card := by
  let s : Axes := ⟨0,1,2,by decide,by decide,by decide⟩
  obtain ⟨i,hi⟩ := corner_exists D s
  obtain ⟨j,hj⟩ := corner_exists D s.rot
  obtain ⟨k,hk⟩ := corner_exists D s.rot.rot
  change Corner c L s.b j at hj
  change Corner c L s.d k at hk
  have ij : side L (c i) ≠ side L (c j) := fun e => distinct_corner D hn s.ab hi hj (D.perfect e)
  have ik : side L (c i) ≠ side L (c k) := fun e => distinct_corner D hn s.ad hi hk (D.perfect e)
  have jk : side L (c j) ≠ side L (c k) := fun e => distinct_corner D hn s.bd hj hk (D.perfect e)
  by_cases a : side L (c i)<side L (c j)
  · by_cases b : side L (c i)<side L (c k)
    · exact down_smallest D hn s hi hj hk a b
    · exact down_smallest D hn s.rot.rot hk hi hj (by omega) (by omega)
  · by_cases b : side L (c j)<side L (c k)
    · exact down_smallest D hn s.rot hj hk hi b (by omega)
    · exact down_smallest D hn s.rot.rot hk hi hj (by omega) (by omega)

/-- The five upward tiles and three downward tiles give the lower bound. -/
theorem eight_le_grid (D : Dissection n L c) (hn : 2≤n) : 8≤n := by
  have up : 5 ≤ (upSet L c).card := (five_up_and_noncorner D hn).1
  have down : 3 ≤ (downSet L c).card := three_down_grid D hn
  have both := counts (L:=L) (c:=c)
  omega

open EquilateralDissection

theorem orientations_regions {n : ℕ} (hn : 2≤n) {L : ℤ} (hL : 0 < L) (s : Fin n → Tile)
    (hsize : ∀ i, (s i).k ≠ 0)
    (hcover : (⋃ i, (s i).region) = (⟨0,0,L⟩ : Tile).region)
    (hdis : ∀ i j, i≠j → Disjoint (interior (s i).region) (interior (s j).region))
    (hperf : ∀ i j, i≠j → ∀ v : ObliquePlane, (s j).region ≠ (fun z => z+v) '' (s i).region) :
    5 ≤ (Finset.univ.filter fun i => 0<(s i).k).card ∧
    3 ≤ (Finset.univ.filter fun i => (s i).k<0).card := by
  have D := grid_of_regions hL s hsize hcover hdis hperf
  simpa only [cuts_side] using And.intro (five_up_and_noncorner D hn).1 (three_down_grid D hn)

theorem eight_le_regions {n : ℕ} (hn : 2≤n) {L : ℤ} (hL : 0 < L) (s : Fin n → Tile)
    (hsize : ∀ i, (s i).k ≠ 0)
    (hcover : (⋃ i, (s i).region) = (⟨0,0,L⟩ : Tile).region)
    (hdis : ∀ i j, i≠j → Disjoint (interior (s i).region) (interior (s j).region))
    (hperf : ∀ i j, i≠j → ∀ v : ObliquePlane, (s j).region ≠ (fun z => z+v) '' (s i).region) :
    8 ≤ n := eight_le_grid (grid_of_regions hL s hsize hcover hdis hperf) hn

end PerfectGrid



namespace EquilateralDissection
open OMA.S_oeis_a290653
noncomputable section

private noncomputable def lift (p : ObliquePlane) : Plane :=
  !₂[p.1 + p.2/2, p.2*Real.sqrt 3/2]

/-- The oblique basis comprises the two unit vectors at angles zero and π/3. -/
def embed : ObliquePlane ≃L[ℝ] Plane :=
  LinearEquiv.toContinuousLinearEquiv
  { toFun := lift
    invFun := fun p => (p 0 - p 1/Real.sqrt 3, 2*p 1/Real.sqrt 3)
    left_inv := by
      intro p
      have hh : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      apply Prod.ext
      · change p.1+p.2/2-(p.2*Real.sqrt 3/2)/Real.sqrt 3=p.1
        field_simp; ring
      · change 2*(p.2*Real.sqrt 3/2)/Real.sqrt 3=p.2
        field_simp
    right_inv := by
      intro p
      have hh : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      ext i
      fin_cases i
      · change p 0-p 1/Real.sqrt 3 + 2*p 1/Real.sqrt 3/2=p 0
        field_simp; ring
      · change (2*p 1/Real.sqrt 3)*Real.sqrt 3/2=p 1
        field_simp
    map_add' := by
      intro p q
      ext i
      fin_cases i
      · change (p.1+q.1)+(p.2+q.2)/2 = (p.1+p.2/2)+(q.1+q.2/2)
        ring
      · change (p.2+q.2)*Real.sqrt 3/2 = p.2*Real.sqrt 3/2+q.2*Real.sqrt 3/2
        ring
    map_smul' := by
      intro c p
      ext i
      fin_cases i
      · change c*p.1+c*p.2/2 = c*(p.1+p.2/2)
        ring
      · change c*p.2*Real.sqrt 3/2 = c*(p.2*Real.sqrt 3/2)
        ring }

private theorem dist_sq (p q : ObliquePlane) :
    dist (embed p) (embed q)^2 =
      (p.1-q.1)^2+(p.1-q.1)*(p.2-q.2)+(p.2-q.2)^2 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
  change dist (p.1+p.2/2) (q.1+q.2/2)^2 + dist (p.2*Real.sqrt 3/2) (q.2*Real.sqrt 3/2)^2 = _
  simp only [Real.dist_eq,sq_abs]
  linear_combination ((p.2-q.2)^2/4)*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

private def A (s : Tile) : ObliquePlane := (s.a,s.b)
private def B (s : Tile) : ObliquePlane := ((s.a:ℝ)+s.k,s.b)
private def C (s : Tile) : ObliquePlane := (s.a,(s.b:ℝ)+s.k)

private theorem convex_region (s : Tile) : Convex ℝ s.region := by
  intro x hx y hy u v hu hv huv
  have low {a b c : ℝ} (ha : c ≤ a) (hb : c ≤ b) : c ≤ u*a+v*b := by
    calc c = (u+v)*c := by rw [huv,one_mul]
         _ = u*c+v*c := by ring
         _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ha hu) (mul_le_mul_of_nonneg_left hb hv)
  have high {a b c : ℝ} (ha : a ≤ c) (hb : b ≤ c) : u*a+v*b ≤ c := by
    calc _ ≤ u*c+v*c := add_le_add (mul_le_mul_of_nonneg_left ha hu) (mul_le_mul_of_nonneg_left hb hv)
         _ = (u+v)*c := by ring
         _ = c := by rw [huv,one_mul]
  by_cases hk : 0 < s.k
  · simp [mem_region,hk] at hx hy ⊢
    exact ⟨low hx.1 hy.1,low hx.2.1 hy.2.1,by linarith only [high hx.2.2 hy.2.2]⟩
  · simp [mem_region,hk] at hx hy ⊢
    exact ⟨high hx.1 hy.1,high hx.2.1 hy.2.1,by linarith only [low hx.2.2 hy.2.2]⟩

private theorem hull_of_region (s : Tile) (hn : s.k ≠ 0) :
    s.region = convexHull ℝ {A s,B s,C s} := by
  have hk0 : (s.k:ℝ) ≠ 0 := by exact_mod_cast hn
  apply Set.Subset.antisymm
  · intro z hz
    let u := (z.1-(s.a:ℝ))/s.k
    let v := (z.2-(s.b:ℝ))/s.k
    have h : 0 ≤ u ∧ 0 ≤ v ∧ u+v ≤ 1 := by
      dsimp [u,v]
      rw [←add_div]
      by_cases hp : 0 < s.k
      · have hp' : 0 < (s.k:ℝ) := by exact_mod_cast hp
        simp [mem_region,hp] at hz
        refine ⟨div_nonneg (by linarith [hz.1]) hp'.le,div_nonneg (by linarith [hz.2.1]) hp'.le,?_⟩
        apply (div_le_one hp').2
        linarith [hz.2.2]
      · have hn' : (s.k:ℝ) < 0 := by exact_mod_cast (lt_of_le_of_ne (le_of_not_gt hp) hn)
        simp [mem_region,hp] at hz
        refine ⟨div_nonneg_of_nonpos (by linarith [hz.1]) hn'.le,div_nonneg_of_nonpos (by linarith [hz.2.1]) hn'.le,?_⟩
        apply (div_le_iff_of_neg hn').2
        linarith [hz.2.2]
    apply mem_convexHull_of_exists_fintype (ι:=Fin 3) ![1-u-v,u,v] ![A s,B s,C s]
    · intro i
      fin_cases i <;> simp <;> linarith [h.1,h.2.1,h.2.2]
    · simp [Fin.sum_univ_succ]
    · intro i
      fin_cases i <;> simp
    · apply Prod.ext <;> simp [Fin.sum_univ_succ,A,B,C,u,v] <;> field_simp <;> ring
  · apply convexHull_min _ (convex_region s)
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    by_cases hp : 0 < s.k
    · have hp' : (0:ℝ) ≤ s.k := by exact_mod_cast hp.le
      simp [mem_region,hp,A,B,C]
      repeat' apply And.intro
      all_goals linarith
    · have hp' : (s.k:ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hp
      simp [mem_region,hp,A,B,C]
      repeat' apply And.intro
      all_goals linarith

theorem embedded_equilateral (s : Tile) (hn : s.k ≠ 0) :
    IsEquilateralTriangle (s.k.natAbs:ℝ) (embed '' s.region) := by
  have ha : (s.k.natAbs:ℝ) = |(s.k:ℝ)| := by
    simpa only [Int.cast_natCast,Int.cast_abs] using congrArg (fun x : ℤ => (x:ℝ)) (Int.natCast_natAbs s.k)
  rw [ha]
  have hn' : (s.k:ℝ) ≠ 0 := by exact_mod_cast hn
  have lengths (p q : ObliquePlane) (h : (p.1-q.1)^2+(p.1-q.1)*(p.2-q.2)+(p.2-q.2)^2=(s.k:ℝ)^2) :
      dist (embed p) (embed q)=|(s.k:ℝ)| := by
    have hsq := (dist_sq p q).trans h
    nlinarith [dist_nonneg (x:=embed p) (y:=embed q), abs_nonneg (s.k:ℝ),sq_abs (s.k:ℝ)]
  refine ⟨abs_pos.mpr hn',embed (A s),embed (B s),embed (C s),lengths _ _ ?_,lengths _ _ ?_,lengths _ _ ?_,?_⟩
  · simp [A,B]
  · simp [B,C]; ring
  · simp [C,A]
  · rw [hull_of_region s hn]
    change (embed.toLinearMap '' convexHull ℝ _) = _
    rw [LinearMap.image_convexHull]
    simp only [Set.image_insert_eq, Set.image_singleton]
    rfl

end
end EquilateralDissection



namespace LatticeMoments
open Finset

abbrev Plane := ℝ × ℝ

structure Tile where
  a : ℝ
  b : ℝ
  k : ℝ

def A (s : Tile) : Plane := (s.a,s.b)
def B (s : Tile) : Plane := (s.a+s.k,s.b)
def C (s : Tile) : Plane := (s.a,s.b+s.k)
def outer (L : ℝ) : Tile := ⟨0,0,L⟩

noncomputable def cls (p : Plane) : Plane := (Int.fract p.1,Int.fract p.2)
noncomputable def localize (u : Plane) (f : Plane → ℝ) (p : Plane) :=
  if cls p=u then f p else 0

/-- The signed endpoint balances for horizontal and diagonal tile edges.
Only finitely many endpoints arise. -/
structure Balance {n : ℕ} (s : Fin n → Tile) (L : ℝ) : Prop where
  horizontal : ∀ f : Plane → ℝ, ∑ i, (f (B (s i)) - f (A (s i))) =
    f (B (outer L))-f (A (outer L))
  diagonal : ∀ f : Plane → ℝ, ∑ i, (f (C (s i)) - f (B (s i))) =
    f (C (outer L))-f (B (outer L))

private theorem labels (s : Tile) (hk : ∃ k : ℤ, s.k=k) :
    cls (B s)=cls (A s) ∧ cls (C s)=cls (A s) := by
  obtain ⟨k,hk⟩ := hk
  simp [A,B,C,cls,hk]

/-- Within a single congruence class, the directional moments of the oriented
edge endpoints add up to the sum of the squared signed sides. -/
theorem class_area {n : ℕ} (s : Fin n → Tile) (L : ℝ) (h : Balance s L)
    (hk : ∀ i, ∃ k : ℤ, (s i).k=k) (u : Plane) :
    (∑ i, if cls (A (s i))=u then (s i).k^2 else 0) =
      (if cls (C (outer L))=u then L^2 else 0) := by
  let f := localize u (fun p => p.1*p.2)
  let g := localize u (fun p => p.2^2)
  have he (i : Fin n) :
      (if cls (A (s i))=u then (s i).k^2 else 0) =
      (g (C (s i))-g (B (s i))) - 2*(f (B (s i))-f (A (s i))) := by
    obtain ⟨hb,hc⟩ := labels _ (hk i)
    simp only [f,g,localize,hb,hc]
    split_ifs <;> (simp [A,B,C]; try ring)
  simp_rw [he]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,h.diagonal,h.horizontal]
  simp only [f,g,localize,outer,A,B,C,zero_add,mul_zero,zero_pow (by decide : (2:ℕ)≠0)]
  split_ifs <;> ring

/-- Every anchor in a balanced edge system with integer signed sides is an
integer lattice point. In particular, the outer side is also integral. -/
theorem integral_anchors {n : ℕ} (s : Fin n → Tile) (L : ℝ) (hL : 0<L) (h : Balance s L)
    (hk : ∀ i, ∃ k : ℤ, (s i).k=k) (hn : ∀ i, (s i).k≠0) :
    (∃ m : ℤ, L=m) ∧ ∀ i, (∃ a : ℤ, (s i).a=a) ∧ (∃ b : ℤ, (s i).b=b) := by
  have same (i : Fin n) : cls (A (s i))=cls (C (outer L)) := by
    by_contra diff
    have ha := class_area s L h hk (cls (A (s i)))
    rw [if_neg (Ne.symm diff)] at ha
    have le := Finset.single_le_sum (f:=fun j : Fin n => if cls (A (s j))=cls (A (s i)) then (s j).k^2 else 0)
      (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ i)
    rw [ha,if_pos rfl] at le
    exact (not_le_of_gt (sq_pos_of_ne_zero (hn i))) le
  have endClass : cls (B (outer L))=cls (C (outer L)) := by
    by_contra diff
    let u := cls (B (outer L))
    let f := localize u Prod.fst
    have ends (i : Fin n) : f (B (s i))-f (A (s i))=0 := by
      have hb := (labels _ (hk i)).1
      simp [f,localize,hb,same i,u,Ne.symm diff]
    have hh := h.horizontal f
    simp_rw [ends] at hh
    have atB : f (B (outer L))=L := by simp [f,localize,u,B,outer]
    have atA : f (A (outer L))=0 := by
      unfold f localize
      split_ifs <;> rfl
    rw [atB,atA,sub_zero,Finset.sum_const_zero] at hh
    exact hL.ne hh
  have fL : Int.fract L=0 := by
    simpa [cls,outer,B,C] using congrArg Prod.fst endClass
  obtain ⟨k,hkL⟩ := Int.fract_eq_zero_iff.mp fL
  refine ⟨⟨k,hkL.symm⟩,fun i => ?_⟩
  have ha : Int.fract (s i).a=0 := by simpa [cls,outer,A,C] using congrArg Prod.fst (same i)
  have hb : Int.fract (s i).b=0 := by simpa [cls,outer,A,C,fL] using congrArg Prod.snd (same i)
  obtain ⟨a,ha'⟩ := Int.fract_eq_zero_iff.mp ha
  obtain ⟨b,hb'⟩ := Int.fract_eq_zero_iff.mp hb
  exact ⟨⟨a,ha'.symm⟩,⟨b,hb'.symm⟩⟩

end LatticeMoments
namespace LatticeMoments
open Finset
noncomputable section
open Classical

def flag (p : Prop) : ℝ := if p then 1 else 0
def above (x a : ℝ) (right : Bool) : Prop := if right then a ≤ x else a < x
def below (x a : ℝ) (right : Bool) : Prop := if right then x < a else x ≤ a

def xSector (s : Tile) (p : Plane) (right : Bool) : Prop :=
  if 0<s.k then above p.1 s.a right ∧ below (p.1+p.2) (s.a+s.b+s.k) right
  else below p.1 s.a right ∧ above (p.1+p.2) (s.a+s.b+s.k) right

def ySector (s : Tile) (p : Plane) (up : Bool) : Prop :=
  if 0<s.k then above p.2 s.b up else below p.2 s.b up

def sector (s : Tile) (p : Plane) (right up : Bool) : ℝ :=
  flag (xSector s p right) * flag (ySector s p up)

private theorem vertical_jump (x a : ℝ) :
    flag (above x a true)-flag (above x a false) = flag (x=a) ∧
    flag (below x a true)-flag (below x a false) = -flag (x=a) := by
  rcases lt_trichotomy x a with h|h|h <;> simp_all [flag,above,below,
    le_of_lt,ne_of_lt,ne_of_gt,not_lt_of_ge,not_le_of_gt]

private theorem interval_jump (x l r : ℝ) (hlr : l<r) :
    flag (l≤x ∧ x<r) - flag (l<x ∧ x≤r) = flag (x=l)-flag (x=r) := by
  rcases lt_trichotomy x l with hl|hl|hl <;> rcases lt_trichotomy x r with hr|hr|hr <;>
    simp_all [flag,le_of_lt,ne_of_lt,ne_of_gt,not_lt_of_ge,not_le_of_gt]

/-- Four open sectors around a point detect its net horizontal endpoint count. -/
theorem endpoint_jump (s : Tile) (p : Plane) (hk : s.k≠0) :
    sector s p true true - sector s p true false -
      sector s p false true + sector s p false false = flag (p=A s)-flag (p=B s) := by
  obtain ⟨x,y⟩ := p
  have fact : sector s (x,y) true true - sector s (x,y) true false -
      sector s (x,y) false true + sector s (x,y) false false =
      (flag (xSector s (x,y) true)-flag (xSector s (x,y) false))*
        (flag (ySector s (x,y) true)-flag (ySector s (x,y) false)) := by
    unfold sector; ring
  rw [fact]
  by_cases hp : 0<s.k
  · simp only [ySector,if_pos hp,vertical_jump]
    by_cases hy : y=s.b
    · subst y
      have hi := interval_jump x s.a (s.a+s.k) (by linarith)
      have unitFlag : flag True=1 := by simp [flag]
      simpa [xSector,above,below,hp,A,B,Prod.ext_iff,add_right_comm s.a s.b s.k,unitFlag] using hi
    · simp [flag,hy,A,B,Prod.ext_iff]
  · have hn : s.k<0 := lt_of_le_of_ne (le_of_not_gt hp) hk
    simp only [ySector,if_neg hp]
    rw [(vertical_jump y s.b).2]
    by_cases hy : y=s.b
    · subst y
      have hi := interval_jump x (s.a+s.k) s.a (by linarith)
      have e2 : s.a+s.b+s.k < x+s.b ↔ s.a+s.k<x := by constructor <;> intro h <;> linarith
      have e3 : s.a+s.b+s.k ≤ x+s.b ↔ s.a+s.k≤x := by constructor <;> intro h <;> linarith
      have unitFlag : flag True=1 := by simp [flag]
      simp [xSector,hp,above,below,e2,e3,A,B,unitFlag,and_comm] at hi ⊢
      linarith
    · simp [flag,hy,A,B,Prod.ext_iff]

end
end LatticeMoments
namespace LatticeMoments
noncomputable section
open Classical Finset

def SectorCover {n : ℕ} (s : Fin n → Tile) (t : Tile) :=
  ∀ p r u, ∑ i, sector (s i) p r u = sector t p r u

theorem horizontal_from_sectors {n : ℕ} (s : Fin n → Tile) (t : Tile)
    (hn : ∀ i, (s i).k≠0) (ht : t.k≠0) (h : SectorCover s t) (f : Plane → ℝ) :
    ∑ i, (f (B (s i))-f (A (s i))) = f (B t)-f (A t) := by
  have per (p : Plane) : ∑ i, (flag (p=A (s i))-flag (p=B (s i))) =
      flag (p=A t)-flag (p=B t) := by
    simp_rw [←endpoint_jump (s _) p (hn _)]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
      h,h,h,h,endpoint_jump _ _ ht]
  let U : Finset Plane := (univ.image fun i => A (s i)) ∪
    (univ.image fun i => B (s i)) ∪ {A t, B t}
  have ea (i : Fin n) : A (s i) ∈ U := by simp [U]
  have eb (i : Fin n) : B (s i) ∈ U := by simp [U]
  have eA : A t ∈ U := by simp [U]
  have eB : B t ∈ U := by simp [U]
  have atOne (q : Plane) (hq : q∈U) : ∑ p ∈ U, f p * flag (p=q) = f q := by
    simp [flag,mul_ite,hq]
  have mass (a b : Plane) (ha : a∈U) (hb : b∈U) :
      ∑ p ∈ U, f p*(flag (p=a)-flag (p=b)) = f a-f b := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib,atOne _ ha,atOne _ hb]
  have e := calc
    ∑ i, (f (A (s i))-f (B (s i))) =
        ∑ i, ∑ p ∈ U, f p*(flag (p=A (s i))-flag (p=B (s i))) := by
      apply sum_congr rfl; intro i _; exact (mass _ _ (ea _) (eb _)).symm
    _ = ∑ p ∈ U, f p*(flag (p=A t)-flag (p=B t)) := by
      rw [Finset.sum_comm]
      apply sum_congr rfl; intro p _
      rw [←Finset.mul_sum,per]
    _ = f (A t)-f (B t) := mass _ _ eA eB
  rw [sum_sub_distrib] at *
  linarith
end
end LatticeMoments
namespace LatticeMoments
noncomputable section
open Classical Finset

def contains (s : Tile) (p : Plane) : Prop :=
  if 0<s.k then s.a≤p.1 ∧ s.b≤p.2 ∧ p.1+p.2 ≤ s.a+s.b+s.k
  else p.1 ≤ s.a ∧ p.2 ≤ s.b ∧ s.a+s.b+s.k≤p.1+p.2

def Tile.region (s : Tile) : Set Plane := {p | contains s p}

def strict (s : Tile) (p : Plane) : Prop :=
  if 0<s.k then s.a<p.1 ∧ s.b<p.2 ∧ p.1+p.2<s.a+s.b+s.k
  else p.1<s.a ∧ p.2<s.b ∧ s.a+s.b+s.k<p.1+p.2

structure Tiling {n : ℕ} (s : Fin n → Tile) (t : Tile) : Prop where
  cover : ∀ p, contains t p ↔ ∃ i, contains (s i) p
  pairwise : ∀ p i j, strict (s i) p → strict (s j) p → i=j

private def tol (x a : ℝ) := if x=a then 1 else |x-a|/10

private theorem tol_pos (x a : ℝ) : 0<tol x a := by
  unfold tol; split_ifs with h
  · norm_num
  · exact div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) (by norm_num)

private theorem probe_order (x a e v : ℝ) (he : 0<e) (hd : e≤tol x a)
    (hv : -3≤v ∧ v≤3) (hn : v≠0) (r : Bool) (hr : r=true ↔ 0<v) :
    (a≤x+e*v ↔ above x a r) ∧ (a<x+e*v ↔ above x a r) ∧
    (x+e*v≤a ↔ below x a r) ∧ (x+e*v<a ↔ below x a r) := by
  have lo := mul_nonneg he.le (show 0≤v+3 by linarith [hv.1])
  have hi := mul_nonneg he.le (show 0≤3-v by linarith [hv.2])
  rcases lt_trichotomy x a with h|h|h
  · simp [tol,ne_of_lt h,abs_of_neg (sub_neg.mpr h)] at hd
    have z : x+e*v<a := by linarith
    cases r <;> simp [above,below,z,h,le_of_lt,not_lt_of_ge,not_le_of_gt]
  · subst a
    cases r
    · have vh : v<0 := by simp at hr; exact lt_of_le_of_ne hr hn
      have z : x+e*v<x := by linarith [mul_neg_of_pos_of_neg he vh]
      simp [above,below,z,le_of_lt,not_lt_of_ge,not_le_of_gt]
    · have vh : 0<v := hr.mp rfl
      have z : x<x+e*v := by linarith [mul_pos he vh]
      simp [above,below,z,le_of_lt,not_lt_of_ge,not_le_of_gt]
  · simp [tol,ne_of_gt h,abs_of_pos (sub_pos.mpr h)] at hd
    have z : a<x+e*v := by linarith
    cases r <;> simp [above,below,z,h,le_of_lt,not_lt_of_ge,not_le_of_gt]

def radius (s : Tile) (p : Plane) := min (tol p.1 s.a)
  (min (tol p.2 s.b) (tol (p.1+p.2) (s.a+s.b+s.k)))

theorem radius_pos (s : Tile) (p : Plane) : 0 < radius s p := by
  simp [radius,tol_pos]

private def dx (r : Bool) : ℝ := if r then 2 else -2
private def dy (u : Bool) : ℝ := if u then 1 else -1
def probe (p : Plane) (r u : Bool) (e : ℝ) : Plane := (p.1+e*dx r,p.2+e*dy u)

set_option maxHeartbeats 800000 in
theorem sample_sector (s : Tile) (p : Plane) (r u : Bool) (e : ℝ)
    (he : 0<e) (hd : e≤radius s p) :
    (contains s (probe p r u e) ↔ xSector s p r ∧ ySector s p u) ∧
    (strict s (probe p r u e) ↔ xSector s p r ∧ ySector s p u) := by
  rw [radius,le_min_iff,le_min_iff] at hd
  have hx := probe_order p.1 s.a e (dx r) he hd.1
    (by cases r <;> norm_num [dx]) (by cases r <;> norm_num [dx]) r (by cases r <;> norm_num [dx])
  have hy := probe_order p.2 s.b e (dy u) he hd.2.1
    (by cases u <;> norm_num [dy]) (by cases u <;> norm_num [dy]) u (by cases u <;> norm_num [dy])
  have hz := probe_order (p.1+p.2) (s.a+s.b+s.k) e (dx r+dy u) he hd.2.2
    (by cases r <;> cases u <;> norm_num [dx,dy]) (by cases r <;> cases u <;> norm_num [dx,dy])
    r (by cases r <;> cases u <;> norm_num [dx,dy])
  have eqn : (probe p r u e).1+(probe p r u e).2 =
      p.1+p.2+e*(dx r+dy u) := by unfold probe; dsimp; ring
  have reorder (a b c : Prop) : (a ∧ b ∧ c) ↔ (a ∧ c) ∧ b :=
    ⟨fun ⟨ha,hb,hc⟩ => ⟨⟨ha,hc⟩,hb⟩, fun ⟨⟨ha,hc⟩,hb⟩ => ⟨ha,hb,hc⟩⟩
  by_cases hk : 0<s.k
  · simp only [contains,strict,xSector,ySector,if_pos hk]
    simp only [eqn]
    simp only [probe,hx.1,hx.2.1,hy.1,hy.2.1,hz.2.2.1,hz.2.2.2]
    exact ⟨reorder _ _ _,reorder _ _ _⟩
  · simp only [contains,strict,xSector,ySector,if_neg hk]
    simp only [eqn]
    simp only [probe,hx.2.2.1,hx.2.2.2,hy.2.2.1,hy.2.2.2,hz.1,hz.2.1]
    exact ⟨reorder _ _ _,reorder _ _ _⟩

end
end LatticeMoments
namespace LatticeMoments
noncomputable section
open Classical Finset

private theorem common_radius {n : ℕ} (s : Fin n → Tile) (t : Tile) (p : Plane) :
    ∃ e : ℝ, 0<e ∧ e≤radius t p ∧ ∀ i, e≤radius (s i) p := by
  have forSet (U : Finset (Fin n)) : ∃ e : ℝ, 0<e ∧ e≤radius t p ∧ ∀ i ∈ U, e≤radius (s i) p := by
    induction U using Finset.induction_on with
    | empty => exact ⟨radius t p,radius_pos _ _,le_rfl,by simp⟩
    | @insert i U _ ih =>
      obtain ⟨e,he,ht,hU⟩ := ih
      refine ⟨min e (radius (s i) p),lt_min he (radius_pos _ _),(min_le_left ..).trans ht,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|h
      · exact min_le_right .. 
      · exact (min_le_left ..).trans (hU _ h)
  simpa using forSet univ

theorem Tiling.toSectors {n : ℕ} {s : Fin n → Tile} {t : Tile} (h : Tiling s t) : SectorCover s t := by
  intro p r u
  obtain ⟨e,he,ht,hs⟩ := common_radius s t p
  let q := probe p r u e
  have info (v : Tile) (hv : e≤radius v p) :
      (sector v p r u = (if contains v q then 1 else 0)) ∧ (contains v q ↔ strict v q) := by
    obtain ⟨hc,hi⟩ := sample_sector v p r u e he hv
    refine ⟨?_,hc.trans hi.symm⟩
    simp only [q,hc,sector,flag]
    split_ifs <;> simp_all
  rw [(info _ ht).1]
  simp_rw [(info (s _) (hs _)).1]
  by_cases ct : contains t q
  · rw [if_pos ct]
    obtain ⟨i,ci⟩ := (h.cover q).1 ct
    rw [Finset.sum_eq_single i,if_pos ci]
    · intro j _ hj
      apply if_neg
      intro cj
      exact hj (h.pairwise q j i ((info _ (hs j)).2.1 cj) ((info _ (hs i)).2.1 ci))
    · simp
  · rw [if_neg ct]
    apply Finset.sum_eq_zero
    intro j _
    exact if_neg (fun cj => ct ((h.cover q).2 ⟨j,cj⟩))

def rotate (L : ℝ) (s : Tile) : Tile := ⟨s.b,L-s.a-s.b-s.k,s.k⟩
def inversePoint (L : ℝ) (x : Plane) : Plane := (L-x.1-x.2,x.1)

private theorem rotateContains (L : ℝ) (s : Tile) (p : Plane) :
    contains (rotate L s) p ↔ contains s (inversePoint L p) := by
  unfold contains rotate inversePoint
  dsimp
  split_ifs <;> constructor <;> rintro ⟨h1,h2,h3⟩ <;> exact ⟨by linarith,by linarith,by linarith⟩

private theorem rotateStrict (L : ℝ) (s : Tile) (p : Plane) :
    strict (rotate L s) p ↔ strict s (inversePoint L p) := by
  unfold strict rotate inversePoint
  dsimp
  split_ifs <;> constructor <;> rintro ⟨h1,h2,h3⟩ <;> exact ⟨by linarith,by linarith,by linarith⟩

private theorem rotateTiling {n : ℕ} {s : Fin n → Tile} {t : Tile} (h : Tiling s t) (L : ℝ) :
    Tiling (fun i => rotate L (s i)) (rotate L t) := by
  constructor
  · intro p; simpa only [rotateContains] using h.cover (inversePoint L p)
  · intro p i j hi hj
    exact h.pairwise _ _ _ ((rotateStrict ..).1 hi) ((rotateStrict ..).1 hj)

theorem Tiling.balance {n : ℕ} {s : Fin n → Tile} {L : ℝ}
    (h : Tiling s (outer L)) (ht : L≠0) (hn : ∀ i, (s i).k≠0) : Balance s L := by
  refine ⟨horizontal_from_sectors _ _ hn ht h.toSectors,?_⟩
  intro f
  have hh := horizontal_from_sectors (fun i => rotate L (s i)) (rotate L (outer L))
    hn ht (rotateTiling h L).toSectors (fun p => f (inversePoint L p))
  have ra (v : Tile) : inversePoint L (A (rotate L v)) = B v := by
    ext <;> (simp [inversePoint,rotate,A,B]; try ring)
  have rb (v : Tile) : inversePoint L (B (rotate L v)) = C v := by
    ext <;> (simp [inversePoint,rotate,B,C]; try ring)
  simpa only [ra,rb] using hh

/-- Every aligned dissection by signed integer-side triangles has all vertices in the same
triangular lattice, even when its anchor coordinates initially range over the reals. -/
theorem integral_anchors_of_tiling {n : ℕ} {s : Fin n → Tile} {L : ℝ} (hL : 0<L)
    (h : Tiling s (outer L)) (hk : ∀ i, ∃ k : ℤ, (s i).k=k) (hn : ∀ i, (s i).k≠0) :
    (∃ m : ℤ, L=m) ∧ ∀ i, (∃ a : ℤ, (s i).a=a) ∧ (∃ b : ℤ, (s i).b=b) :=
  integral_anchors s L hL (h.balance hL.ne' hn) hk hn
end
end LatticeMoments
namespace LatticeMoments
noncomputable section
open Classical Set

private theorem strict_in_region (s : Tile) : {p | strict s p} ⊆ interior s.region := by
  apply interior_maximal
  · intro z hz
    change strict s z at hz
    change contains s z
    unfold strict at hz; unfold contains
    split_ifs at hz ⊢ <;> exact ⟨hz.1.le,hz.2.1.le,hz.2.2.le⟩
  · by_cases hp : 0<s.k
    · have form : {p : Plane | strict s p} = {p : Plane | s.a<p.1} ∩
          ({p : Plane | s.b<p.2} ∩ {p : Plane | p.1+p.2<s.a+s.b+s.k}) := by
        ext p; simp [strict,hp]
      rw [form]
      exact (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
    · have form : {p : Plane | strict s p} = {p : Plane | p.1<s.a} ∩
          ({p : Plane | p.2<s.b} ∩ {p : Plane | s.a+s.b+s.k<p.1+p.2}) := by
        ext p; simp [strict,hp]
      rw [form]
      exact (isOpen_lt continuous_fst continuous_const).inter ((isOpen_lt continuous_snd continuous_const).inter
        (isOpen_lt continuous_const (continuous_fst.add continuous_snd)))

theorem tiling_of_regions {n : ℕ} {s : Fin n → Tile} {t : Tile}
    (hcov : (⋃ i, (s i).region) = t.region)
    (hd : ∀ i j, i≠j → Disjoint (interior (s i).region) (interior (s j).region)) : Tiling s t := by
  constructor
  · intro p
    change p ∈ t.region ↔ ∃ i, p ∈ (s i).region
    rw [←hcov,Set.mem_iUnion]
  · intro p i j hi hj
    by_contra h
    exact Set.disjoint_left.mp (hd i j h) (strict_in_region (s i) hi) (strict_in_region (s j) hj)

/-- The common integer lattice and the strict lower bound are consequences of integral
side lengths in an aligned chart. Anchor positions and the outer length start out real. -/
theorem aligned_eight {n : ℕ} (hn : 2≤n) {L : ℝ} (hL : 0<L) (s : Fin n → Tile)
    (hk : ∀ i, ∃ k : ℤ, (s i).k=k) (hnz : ∀ i, (s i).k≠0)
    (hcov : (⋃ i, (s i).region) = (outer L).region)
    (hd : ∀ i j, i≠j → Disjoint (interior (s i).region) (interior (s j).region))
    (hp : ∀ i j, i≠j → ∀ v : Plane, (s j).region ≠ (fun z => z+v) '' (s i).region) :
    8≤n ∧ 5≤(Finset.univ.filter fun i => 0<(s i).k).card ∧
          3≤(Finset.univ.filter fun i => (s i).k<0).card := by
  obtain ⟨⟨M,hM⟩,ha⟩ := integral_anchors_of_tiling hL (tiling_of_regions hcov hd) hk hnz
  choose a ha' using fun i => (ha i).1
  choose b hb' using fun i => (ha i).2
  choose k hk' using hk
  let z : Fin n → EquilateralDissection.Tile := fun i => ⟨a i,b i,k i⟩
  have reg (i : Fin n) : (z i).region = (s i).region := by
    ext p
    rw [EquilateralDissection.mem_region]
    change _ ↔ contains (s i) p
    simp [z,contains,ha' i,hb' i,hk' i]
  have outerReg : (⟨0,0,M⟩ : EquilateralDissection.Tile).region=(outer L).region := by
    ext p; rw [EquilateralDissection.mem_region]
    change _ ↔ contains (outer L) p
    simp [outer,contains,hM]
  have hcZ : (⋃ i, (z i).region)=(⟨0,0,M⟩ : EquilateralDissection.Tile).region := by
    simpa only [reg,outerReg] using hcov
  have hdZ : ∀ i j, i≠j → Disjoint (interior (z i).region) (interior (z j).region) := by
    simpa only [reg] using hd
  have hpZ : ∀ i j, i≠j → ∀ v : Plane, (z j).region ≠ (fun p => p+v) '' (z i).region := by
    simpa only [reg] using hp
  have hm : 0<M := by exact_mod_cast hM ▸ hL
  have nz (i : Fin n) : (z i).k≠0 := by
    change k i≠0
    exact_mod_cast (show (k i:ℝ)≠0 from hk' i ▸ hnz i)
  have e := PerfectGrid.eight_le_regions hn hm z nz hcZ hdZ hpZ
  have o := PerfectGrid.orientations_regions hn hm z nz hcZ hdZ hpZ
  refine ⟨e,?_⟩
  simpa [z,hk'] using o
end
end LatticeMoments
namespace LatticeMoments
noncomputable section
open Classical Set

/-- Squared Euclidean length in the basis of two unit vectors at angle π/3. -/
def normSq (p q : Plane) : ℝ := (p.1-q.1)^2 + (p.1-q.1)*(p.2-q.2) + (p.2-q.2)^2

private theorem squared_offset (a x y : ℝ) (hn : a≠0) (e1 : x^2+x*y+y^2=a^2)
    (e2 : (x-a)^2+(x-a)*y+y^2=a^2) :
    (x=0 ∧ y=a) ∨ (x=a ∧ y= -a) := by
  have prod : a*(2*x+y-a)=0 := by linear_combination e1-e2
  have line := (mul_eq_zero.mp prod).resolve_left hn
  have second : (y-a)*(y+a)=0 := by
    linear_combination (4/3)*e1 -(1/3)*(2*x+y+a)*line
  rcases mul_eq_zero.mp second with yp|yn
  · left; constructor <;> linarith
  · right; constructor <;> linarith

private theorem horizontal_vertices (p q r : Plane) (d : ℝ) (hd : 0<d) (hy : p.2=q.2)
    (e1 : normSq p q=d^2) (e2 : normSq q r=d^2) (e3 : normSq r p=d^2) :
    ∃ t : Tile, (t.k=d ∨ t.k= -d) ∧ {p,q,r} = ({A t,B t,C t} : Set Plane) := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,b'⟩ := q
  obtain ⟨x,y⟩ := r
  change b=b' at hy
  subst b'
  simp [normSq] at e1 e2 e3
  have ne : c-a≠0 := by
    intro h
    have z : c=a := by linarith
    subst c
    nlinarith
  have h1 : (x-a)^2+(x-a)*(y-b)+(y-b)^2=(c-a)^2 := by nlinarith
  have h2 : ((x-a)-(c-a))^2+((x-a)-(c-a))*(y-b)+(y-b)^2=(c-a)^2 := by nlinarith
  have lengths : c-a=d ∨ c-a= -d := by
    have eq : ((c-a)-d)*((c-a)+d)=0 := by nlinarith
    rcases mul_eq_zero.mp eq with h|h <;> [left;right] <;> linarith
  rcases squared_offset _ _ _ ne h1 h2 with ⟨hx,hy⟩|⟨hx,hy⟩
  · refine ⟨⟨a,b,c-a⟩,lengths,?_⟩
    have xx : x=a := by linarith
    have yy : y=b+(c-a) := by linarith
    simp [A,B,C,xx,yy]
  · refine ⟨⟨c,b,a-c⟩,?_,?_⟩
    · rcases lengths with h|h <;> [right;left] <;> linarith
    · have xx : x=c := by linarith
      have yy : y=b+(a-c) := by linarith
      simp [A,B,C,xx,yy,Set.insert_comm]

/-- One horizontal edge suffices to classify an equilateral triangular vertex set in
an aligned oblique chart. The signs distinguish up and down orientations. -/
theorem classify_vertices (p q r : Plane) (d : ℝ) (hd : 0<d)
    (hpar : p.2=q.2 ∨ q.2=r.2 ∨ r.2=p.2)
    (e1 : normSq p q=d^2) (e2 : normSq q r=d^2) (e3 : normSq r p=d^2) :
    ∃ t : Tile, (t.k=d ∨ t.k= -d) ∧ {p,q,r} = ({A t,B t,C t} : Set Plane) := by
  rcases hpar with h|h|h
  · exact horizontal_vertices _ _ _ d hd h e1 e2 e3
  · obtain ⟨t,he,ht⟩ := horizontal_vertices _ _ _ d hd h e2 e3 e1
    exact ⟨t,he,by rw [←ht]; ext z; simp; tauto⟩
  · obtain ⟨t,he,ht⟩ := horizontal_vertices _ _ _ d hd h e3 e1 e2
    exact ⟨t,he,by rw [←ht]; ext z; simp; tauto⟩
end
end LatticeMoments
namespace LatticeMoments
noncomputable section
open Classical
private theorem convex_region (s : Tile) : Convex ℝ s.region := by
  intro x hx y hy u v hu hv huv
  have low {a b c : ℝ} (ha : c ≤ a) (hb : c ≤ b) : c ≤ u*a+v*b := by
    calc c = (u+v)*c := by rw [huv,one_mul]
         _ = u*c+v*c := by ring
         _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ha hu) (mul_le_mul_of_nonneg_left hb hv)
  have high {a b c : ℝ} (ha : a ≤ c) (hb : b ≤ c) : u*a+v*b ≤ c := by
    calc _ ≤ u*c+v*c := add_le_add (mul_le_mul_of_nonneg_left ha hu) (mul_le_mul_of_nonneg_left hb hv)
         _ = (u+v)*c := by ring
         _ = c := by rw [huv,one_mul]
  by_cases hk : 0 < s.k
  · simp [Tile.region,contains,hk] at hx hy ⊢
    exact ⟨low hx.1 hy.1,low hx.2.1 hy.2.1,by linarith only [high hx.2.2 hy.2.2]⟩
  · simp [Tile.region,contains,hk] at hx hy ⊢
    exact ⟨high hx.1 hy.1,high hx.2.1 hy.2.1,by linarith only [low hx.2.2 hy.2.2]⟩

theorem hull_of_region (s : Tile) (hn : s.k ≠ 0) :
    s.region = convexHull ℝ {A s,B s,C s} := by
  apply Set.Subset.antisymm
  · intro z hz
    let u := (z.1-(s.a:ℝ))/s.k
    let v := (z.2-(s.b:ℝ))/s.k
    have h : 0 ≤ u ∧ 0 ≤ v ∧ u+v ≤ 1 := by
      dsimp [u,v]
      rw [←add_div]
      by_cases hp : 0 < s.k
      · have hp' : 0 < (s.k:ℝ) := by exact hp
        simp [Tile.region,contains,hp] at hz
        refine ⟨div_nonneg (by linarith [hz.1]) hp'.le,div_nonneg (by linarith [hz.2.1]) hp'.le,?_⟩
        apply (div_le_one hp').2
        linarith [hz.2.2]
      · have hn' : (s.k:ℝ) < 0 := by exact (lt_of_le_of_ne (le_of_not_gt hp) hn)
        simp [Tile.region,contains,hp] at hz
        refine ⟨div_nonneg_of_nonpos (by linarith [hz.1]) hn'.le,div_nonneg_of_nonpos (by linarith [hz.2.1]) hn'.le,?_⟩
        apply (div_le_iff_of_neg hn').2
        linarith [hz.2.2]
    apply mem_convexHull_of_exists_fintype (ι:=Fin 3) ![1-u-v,u,v] ![A s,B s,C s]
    · intro i
      fin_cases i <;> simp <;> linarith [h.1,h.2.1,h.2.2]
    · simp [Fin.sum_univ_succ]
    · intro i
      fin_cases i <;> simp
    · apply Prod.ext <;> simp [Fin.sum_univ_succ,A,B,C,u,v] <;> field_simp <;> ring
  · apply convexHull_min _ (convex_region s)
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    by_cases hp : 0 < s.k
    · have hp' : (0:ℝ) ≤ s.k := by exact hp.le
      simp [Tile.region,contains,hp,A,B,C]
      repeat' apply And.intro
      all_goals linarith
    · have hp' : (s.k:ℝ) ≤ 0 := by exact le_of_not_gt hp
      simp [Tile.region,contains,hp,A,B,C]
      repeat' apply And.intro
      all_goals linarith


end
end LatticeMoments
namespace LatticeMoments
noncomputable section
open Classical Set

/-- A Euclidean-metric equilateral triangular convex hull with a horizontal edge in
oblique coordinates has a signed-halfspace representation of the same integer side. -/
theorem aligned_hull (p q r : Plane) (d : ℝ) (hd : 0<d)
    (hpar : p.2=q.2 ∨ q.2=r.2 ∨ r.2=p.2)
    (e1 : normSq p q=d^2) (e2 : normSq q r=d^2) (e3 : normSq r p=d^2) :
    ∃ t : Tile, (t.k=d ∨ t.k= -d) ∧ convexHull ℝ {p,q,r}=t.region := by
  obtain ⟨t,hs,ht⟩ := classify_vertices p q r d hd hpar e1 e2 e3
  have hk : t.k≠0 := by rcases hs with h|h <;> linarith
  exact ⟨t,hs,by rw [ht,hull_of_region t hk]⟩

theorem eight_for_horizontal_hulls {n : ℕ} (hn : 2≤n) {L : ℝ} (hL : 0<L)
    (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (hfaces : ∀ i, ∃ p q r : Plane, 0<side i ∧
      (p.2=q.2 ∨ q.2=r.2 ∨ r.2=p.2) ∧ normSq p q=(side i:ℝ)^2 ∧
      normSq q r=(side i:ℝ)^2 ∧ normSq r p=(side i:ℝ)^2 ∧ T i=convexHull ℝ {p,q,r})
    (hcov : (⋃ i, T i) = convexHull ℝ {(0,0),(L,0),(0,L)})
    (hd : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (hp : ∀ i j, i≠j → ∀ v : Plane, T j ≠ (fun p => p+v) '' T i) : 8≤n := by
  have each (i : Fin n) : ∃ t : Tile, (t.k=(side i:ℝ) ∨ t.k= -(side i:ℝ)) ∧ T i=t.region := by
    obtain ⟨p,q,r,hpos,hhor,h1,h2,h3,hT⟩ := hfaces i
    obtain ⟨t,he,hr⟩ := aligned_hull p q r _ (by exact_mod_cast hpos) hhor h1 h2 h3
    exact ⟨t,he,hT.trans hr⟩
  choose t hs he using each
  have hk (i : Fin n) : ∃ k : ℤ, (t i).k=k := by
    rcases hs i with h|h
    · exact ⟨(side i:ℤ),by simpa using h⟩
    · exact ⟨-(side i:ℤ),by simpa using h⟩
  have hnz (i : Fin n) : (t i).k≠0 := by
    obtain ⟨_,_,_,hpos,_⟩ := hfaces i
    have h : (0:ℝ)<side i := by exact_mod_cast hpos
    rcases hs i with eq|eq <;> linarith
  have outerHull : (outer L).region = convexHull ℝ {(0,0),(L,0),(0,L)} := by
    simpa [A,B,C,outer] using hull_of_region (outer L) hL.ne'
  apply (aligned_eight hn hL t hk hnz (by simpa only [←he,outerHull] using hcov)
    (by simpa only [←he] using hd) (by simpa only [←he] using hp)).1
end
end LatticeMoments
namespace EquilateralChart
open OMA.S_oeis_a290653
noncomputable section

abbrev Oblique := ℝ × ℝ

def frame (a b c d : ℝ) (hn : a*d-b*c≠0) : Oblique ≃L[ℝ] Plane :=
  LinearEquiv.toContinuousLinearEquiv
  { toFun := fun p => !₂[p.1*a+p.2*c,p.1*b+p.2*d]
    invFun := fun v => ((v 0*d-v 1*c)/(a*d-b*c),(a*v 1-b*v 0)/(a*d-b*c))
    left_inv := by
      intro p
      apply Prod.ext
      · change ((p.1*a+p.2*c)*d-(p.1*b+p.2*d)*c)/(a*d-b*c)=p.1
        apply (div_eq_iff hn).2
        ring
      · change (a*(p.1*b+p.2*d)-b*(p.1*a+p.2*c))/(a*d-b*c)=p.2
        apply (div_eq_iff hn).2
        ring
    right_inv := by
      intro p; ext i; fin_cases i
      · change ((p 0*d-p 1*c)/(a*d-b*c))*a + ((a*p 1-b*p 0)/(a*d-b*c))*c=p 0
        rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_eq_iff hn]
        ring
      · change ((p 0*d-p 1*c)/(a*d-b*c))*b + ((a*p 1-b*p 0)/(a*d-b*c))*d=p 1
        rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_eq_iff hn]
        ring
    map_add' := by
      intro p q; ext i; fin_cases i
      · change (p.1+q.1)*a+(p.2+q.2)*c=(p.1*a+p.2*c)+(q.1*a+q.2*c); ring
      · change (p.1+q.1)*b+(p.2+q.2)*d=(p.1*b+p.2*d)+(q.1*b+q.2*d); ring
    map_smul' := by
      intro m p; ext i; fin_cases i
      · change (m*p.1)*a+(m*p.2)*c=m*(p.1*a+p.2*c); ring
      · change (m*p.1)*b+(m*p.2)*d=m*(p.1*b+p.2*d); ring }

private theorem distance (p q : Plane) :
    dist p q ^ 2 = (p 0-q 0)^2+(p 1-q 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
  simp [Real.dist_eq,sq_abs]

def Q (v w : Oblique) : ℝ := (v.1-w.1)^2+(v.1-w.1)*(v.2-w.2)+(v.2-w.2)^2

/-- Any Euclidean equilateral triple determines a unit oblique frame. Translation by
the first vertex sends the frame triangle to the given triple. The frame records the
entire distance formula and is available as a continuous linear equivalence. -/
theorem for_vertices (p q r : Plane) (L : ℝ) (hL : 0<L) (hpq : dist p q=L)
    (hqr : dist q r=L) (hrp : dist r p=L) :
    ∃ E : Oblique ≃L[ℝ] Plane,
       E (L,0) + p=q ∧ E (0,L) + p=r ∧
       ∀ v w : Oblique, dist (E v) (E w)^2=Q v w := by
  let a := (q 0-p 0)/L
  let b := (q 1-p 1)/L
  let c := (r 0-p 0)/L
  let d := (r 1-p 1)/L
  have z := hL.ne'
  have pu := distance p q
  have pv := distance r p
  have uv := distance q r
  rw [hpq] at pu
  rw [hrp] at pv
  rw [hqr] at uv
  have uu : a^2+b^2=1 := by dsimp [a,b]; field_simp; nlinarith only [pu]
  have vv : c^2+d^2=1 := by dsimp [c,d]; field_simp; nlinarith only [pv]
  have cross : 2*(a*c+b*d)=1 := by dsimp [a,b,c,d]; field_simp; nlinarith only [pu,pv,uv]
  have det : a*d-b*c≠0 := by
    have eq : (a*d-b*c)^2 = (a^2+b^2)*(c^2+d^2)-(a*c+b*d)^2 := by ring
    rw [uu,vv,show a*c+b*d=1/2 by linarith] at eq
    intro hn; rw [hn] at eq; norm_num at eq
  refine ⟨frame a b c d det,?_,?_,?_⟩
  · ext i; fin_cases i
    · change L*a+0*c+p 0=q 0
      dsimp [a]; field_simp; ring
    · change L*b+0*d+p 1=q 1
      dsimp [b]; field_simp; ring
  · ext i; fin_cases i
    · change 0*a+L*c+p 0=r 0
      dsimp [c]; field_simp; ring
    · change 0*b+L*d+p 1=r 1
      dsimp [d]; field_simp; ring
  · intro v w
    rw [distance]
    change ((v.1*a+v.2*c)-(w.1*a+w.2*c))^2 + ((v.1*b+v.2*d)-(w.1*b+w.2*d))^2=Q v w
    unfold Q
    linear_combination (v.1-w.1)^2*uu + (v.2-w.2)^2*vv + ((v.1-w.1)*(v.2-w.2))*cross
end
end EquilateralChart
namespace EquilateralChart
open OMA.S_oeis_a290653
open EquilateralDissection (embed)
noncomputable section

theorem embed_Q (v w : Oblique) : dist (embed v) (embed w)^2=Q v w := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
  change dist (v.1+v.2/2) (w.1+w.2/2)^2 +
    dist (v.2*Real.sqrt 3/2) (w.2*Real.sqrt 3/2)^2 = _
  simp only [Real.dist_eq,sq_abs,Q]
  linear_combination ((v.2-w.2)^2/4)*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

/-- Recenter an arbitrary equilateral triple in the standard Euclidean orientation
while preserving the complete affine and metric structure of its dissection. -/
theorem normalize (p q r : Plane) (L : ℝ) (hL : 0<L) (hpq : dist p q=L)
    (hqr : dist q r=L) (hrp : dist r p=L) :
    ∃ F : Plane ≃ᵃ[ℝ] Plane, Isometry F ∧ F p=0 ∧
      F q=embed (L,0) ∧ F r=embed (0,L) := by
  obtain ⟨E,eqQ,eqR,hE⟩ := for_vertices p q r L hL hpq hqr hrp
  let G : Plane ≃L[ℝ] Plane := E.symm.trans embed
  let F : Plane ≃ᵃ[ℝ] Plane := (AffineEquiv.constVAdd ℝ Plane (-p)).trans G.toLinearEquiv.toAffineEquiv
  have rule (z : Plane) : F z=embed (E.symm (z-p)) := by
    change embed (E.symm ((-p)+z))=embed (E.symm (z-p))
    rw [sub_eq_add_neg,add_comm (-p)]
  have dis (x y : Plane) : dist (F x) (F y)=dist x y := by
    rw [rule,rule]
    have hs := (embed_Q (E.symm (x-p)) (E.symm (y-p))).trans (hE _ _).symm
    rw [E.apply_symm_apply,E.apply_symm_apply,dist_sub_right] at hs
    nlinarith [dist_nonneg (x:=embed (E.symm (x-p))) (y:=embed (E.symm (y-p))),
      dist_nonneg (x:=x) (y:=y)]
  refine ⟨F,isometry_iff_dist_eq.mpr dis,?_,?_,?_⟩
  · simp [rule]
  · rw [rule,←eqQ,add_sub_cancel_right,E.symm_apply_apply]
  · rw [rule,←eqR,add_sub_cancel_right,E.symm_apply_apply]

end
end EquilateralChart
namespace TriangleTransport
open Set
noncomputable section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem interiors (H : X ≃ₜ Y) {A B : Set X} (h : Disjoint (interior A) (interior B)) :
    Disjoint (interior (H '' A)) (interior (H '' B)) := by
  rw [←H.image_interior,←H.image_interior]
  apply Set.disjoint_left.mpr
  rintro z ⟨a,ha,rfl⟩ ⟨b,hb,he⟩
  exact (Set.disjoint_left.mp h) ha (H.injective he ▸ hb)

theorem perfect (E : X ≃ᵃ[ℝ] Y) {A B : Set X}
    (h : ∀ v : X, B ≠ (fun z => z+v) '' A) (v : Y) :
    E '' B ≠ (fun z => z+v) '' (E '' A) := by
  intro he
  let w := E.linear.symm v
  have go (x : X) : E (x+w)=E x+v := by
    calc E (x+w) = E (w +ᵥ x) := by rw [vadd_eq_add,add_comm]
         _ = E.linear w +ᵥ E x := E.map_vadd x w
         _ = E x+v := by simp [vadd_eq_add,w,add_comm]
  apply h w
  ext x
  constructor
  · intro hx
    have mem : E x ∈ (fun z => z+v) '' (E '' A) := he ▸ ⟨x,hx,rfl⟩
    obtain ⟨_,⟨a,ha,rfl⟩,eq⟩ := mem
    exact ⟨a,ha,E.injective ((go a).trans eq)⟩
  · rintro ⟨a,ha,rfl⟩
    have mem : E (a+w) ∈ E '' B := by
      rw [he,go]
      exact ⟨E a,⟨a,ha,rfl⟩,rfl⟩
    obtain ⟨b,hb,eq⟩ := mem
    change a+w∈B
    rw [←E.injective eq]
    exact hb
end
end TriangleTransport
namespace EquilateralChart
open OMA.S_oeis_a290653 Set
open EquilateralDissection (embed)
noncomputable section
open Classical

def HorizontalAlignment : Prop :=
  ∀ {n : ℕ} {L : ℝ}, 0<L → ∀ (side : Fin n → ℕ) (T : Fin n → Set Plane),
    (∀ i, IsEquilateralTriangle (side i) (T i)) →
    ((⋃ i, T i) = convexHull ℝ {0,embed (L,0),embed (0,L)}) →
    (∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j))) →
    ∀ i (a b c : Plane), dist a b=side i → dist b c=side i → dist c a=side i →
      T i=convexHull ℝ {a,b,c} → a 1=b 1 ∨ b 1=c 1 ∨ c 1=a 1

private theorem affHull (F : Plane ≃ᵃ[ℝ] Plane) (a b c : Plane) :
    F '' (convexHull ℝ {a,b,c})= convexHull ℝ {F a,F b,F c} := by
  change F.toAffineMap '' (convexHull ℝ {a,b,c})=_
  rw [AffineMap.image_convexHull]
  simp only [Set.image_insert_eq,Set.image_singleton]
  rfl

private theorem obliqueHull (a b c : Plane) :
    embed.symm '' (convexHull ℝ {a,b,c})= convexHull ℝ {embed.symm a,embed.symm b,embed.symm c} := by
  change embed.symm.toLinearMap '' (convexHull ℝ {a,b,c})=_
  rw [LinearMap.image_convexHull]
  simp only [Set.image_insert_eq,Set.image_singleton]
  rfl

theorem eight_of_alignment (align : HorizontalAlignment) {n : ℕ} (hn : 2≤n)
    (h : HasPerfectDissection n) : 8≤n := by
  obtain ⟨L,S,side,T,⟨hL,p,q,r,hpq,hqr,hrp,hS⟩,hf,hcov,hd,hp⟩ := h
  obtain ⟨F,hF,hFp,hFq,hFr⟩ := normalize p q r L hL hpq hqr hrp
  let HF : Plane ≃ₜ Plane := (IsometryEquiv.mk F.toEquiv hF).toHomeomorph
  let U := fun i => F '' T i
  have faces (i : Fin n) : IsEquilateralTriangle (side i) (U i) := by
    obtain ⟨hs,a,b,c,hab,hbc,hca,hu⟩ := hf i
    exact ⟨hs,F a,F b,F c,(hF.dist_eq _ _).trans hab,(hF.dist_eq _ _).trans hbc,
      (hF.dist_eq _ _).trans hca,by simp [U,hu,affHull]⟩
  have cov : (⋃ i, U i)=convexHull ℝ {0,embed (L,0),embed (0,L)} := by
    change (⋃ i, F '' T i)=_
    rw [←Set.image_iUnion,hcov,hS,affHull,hFp,hFq,hFr]
  have dis (i j : Fin n) (hij : i≠j) : Disjoint (interior (U i)) (interior (U j)) :=
    TriangleTransport.interiors HF (hd i j hij)
  have per (i j : Fin n) (hij : i≠j) : ∀ v : Plane, U j ≠ (fun z => z+v) '' U i :=
    TriangleTransport.perfect F (hp i j hij)
  let V := fun i => embed.symm '' U i
  have metric (a b : Plane) :
      LatticeMoments.normSq (embed.symm a) (embed.symm b) = dist a b^2 := by
    simpa [Q,LatticeMoments.normSq] using (embed_Q (embed.symm a) (embed.symm b)).symm
  have level (a b : Plane) (hh : a 1=b 1) : (embed.symm a).2=(embed.symm b).2 := by
    change 2*(a 1)/Real.sqrt 3=2*(b 1)/Real.sqrt 3
    rw [hh]
  apply LatticeMoments.eight_for_horizontal_hulls hn hL V side
  · intro i
    obtain ⟨hs,a,b,c,hab,hbc,hca,hu⟩ := faces i
    have hor := align hL side U faces cov dis i a b c hab hbc hca hu
    refine ⟨embed.symm a,embed.symm b,embed.symm c,by exact_mod_cast hs,?_,
      by rw [metric,hab],by rw [metric,hbc],by rw [metric,hca],?_⟩
    · exact hor.imp (level _ _) (Or.imp (level _ _) (level _ _))
    · dsimp only [V]
      rw [hu,obliqueHull]
  · change (⋃ i, embed.symm '' U i)=_
    rw [←Set.image_iUnion,cov,obliqueHull]
    simp
    rfl
  · intro i j hij
    exact TriangleTransport.interiors embed.symm.toHomeomorph (dis i j hij)
  · intro i j hij
    exact TriangleTransport.perfect embed.symm.toLinearEquiv.toAffineEquiv (per i j hij)
end
end EquilateralChart

namespace PerfectGrid.Pocket
open PerfectGrid.Corners PerfectGrid.Incidence
variable {n : ℕ} {L : ℤ} {c : Fin n → Point}

/-- A half-integral slice across an exposed corner pocket cannot switch among down
tiles. This holds without assuming anything about the number of down tiles. -/
theorem force_down (D : Dissection n L c) (s : Axes) (p : ℤ) (hp : 0<p) (hL : p<L)
    (h : ∀ i x, total x=8*L → 0<x s.a → x s.a<8*p → 0<x s.b → x s.b<8*p →
      x s.a+x s.b=8*p+4 → InTile L (c i) x → side L (c i)<0) :
    ∃ v, side L (c v)= -p ∧ c v s.a=p ∧ c v s.b=p ∧ c v s.d=L-p := by
  let x (j : ℤ) := point s (8*j+6) (8*(p-j)-2) (8*(L-p)-4)
  let bridge (j : ℤ) := point s (8*j+9) (8*(p-j)-5) (8*(L-p)-4)
  have tx j : total (x j)=8*L := by simp [x]; ring
  have tb j : total (bridge j)=8*L := by simp [bridge]; ring
  have internal {i : Fin n} {j : ℤ} (t : InTile L (c i) (x j))
      (neg : side L (c i)<0) : Inside L (c i) (x j) := by
    simp only [InTile,Inside,if_neg (not_lt_of_ge neg.le)] at t ⊢
    refine by_axes s ?_ ?_ ?_
    all_goals first
      | have h := t s.a; simp [x] at h ⊢; omega
      | have h := t s.b; simp [x] at h ⊢; omega
      | have h := t s.d; simp [x] at h ⊢; omega
  have ox : InOuter L (x 0) := by
    refine ⟨tx _,by_axes s ?_ ?_ ?_⟩ <;> simp [x] <;> omega
  obtain ⟨v,hv⟩ := D.cover _ ox
  have nv : side L (c v)<0 := h _ _ (tx _) (by simp [x]) (by simp [x]; omega)
    (by simp [x]; omega) (by simp [x]) (by simp [x]; ring) hv
  have allx (j : ℕ) (hj : (j:ℤ)<p) : Inside L (c v) (x j) := by
    induction j with
    | zero => simpa using internal hv nv
    | succ j ih =>
      have hj' : (j:ℤ)+1<p := by exact_mod_cast hj
      have oj : 0≤(j:ℤ) := by positivity
      have old := ih (by omega)
      have ob : InOuter L (bridge j) := by
        refine ⟨tb _,by_axes s ?_ ?_ ?_⟩ <;> simp [bridge] <;> omega
      obtain ⟨w,hw⟩ := D.cover _ ob
      have nw : side L (c w)<0 := h _ _ (tb _) (by simp [bridge]; omega) (by simp [bridge]; omega)
        (by simp [bridge]; omega) (by simp [bridge]; omega) (by simp [bridge]; ring) hw
      rw [InTile,if_neg (not_lt_of_ge nw.le)] at hw
      have ha := hw s.a
      have hb := hw s.b
      have hd := hw s.d
      simp [bridge] at ha hb hd
      have first : Inside L (c w) (x j) := by
        rw [Inside,if_neg (not_lt_of_ge nw.le)]
        refine by_axes s ?_ ?_ ?_ <;> simp [x] <;> omega
      have eq := D.disjoint v w _ (tx _) old first
      rw [eq,Inside,if_neg (not_lt_of_ge nw.le)]
      refine by_axes s ?_ ?_ ?_ <;> simp [x] <;> omega
  have last := allx (p-1).toNat (by rw [Int.toNat_of_nonneg (by omega)]; omega)
  rw [Inside,if_neg (not_lt_of_ge nv.le)] at last
  have high := last s.a
  simp [x] at high
  rw [InTile,if_neg (not_lt_of_ge nv.le)] at hv
  have upper := hv s.b
  have other := hv s.d
  simp [x] at upper other
  have lowA := D.contained v s.a
  have lowB := D.contained v s.b
  simp only [min_eq_right nv.le] at lowA lowB
  have sum := side_axes (L:=L) s (c v)
  exact ⟨v,by omega,by omega,by omega,by omega⟩

end PerfectGrid.Pocket
namespace PerfectGrid.Pocket
open PerfectGrid.Corners PerfectGrid.Incidence
variable {n : ℕ} {L : ℤ} {c : Fin n → Point}

/-- The eighth-grid point just across the right side of the pocket's forced down
tile belongs to an up tile. Two nearby points would otherwise be strictly in
two different down tiles. -/
theorem exposed (D : Dissection n L c) (s : Axes) {p : ℤ} (hp : 0<p) (sz : 2*p<L)
    {v : Fin n} (vk : side L (c v)= -p)
    (va : c v s.a=p) (vb : c v s.b=p) (vd : c v s.d=L-p) :
    ∃ w, 0<side L (c w) ∧ c w s.a≤p ∧ c w s.b<p ∧ c w s.d≤L-2*p := by
  let x := point s (8*p+1) (8*p-3) (8*(L-2*p)+2)
  let y := point s (8*p-1) (8*p-3) (8*(L-2*p)+4)
  have tx : total x=8*L := by simp [x]; ring
  have ty : total y=8*L := by simp [y]; ring
  have ox : InOuter L x := ⟨tx,by
    refine by_axes s ?_ ?_ ?_ <;> simp [x] <;> omega⟩
  obtain ⟨w,hw⟩ := D.cover _ ox
  have pos : 0<side L (c w) := by
    by_contra bad
    rw [InTile,if_neg bad] at hw
    have ha := hw s.a; have hb := hw s.b; have hd := hw s.d
    simp [x] at ha hb hd
    have wy : Inside L (c w) y := by
      rw [Inside,if_neg bad]
      refine by_axes s ?_ ?_ ?_ <;> simp [y] <;> omega
    have vy : Inside L (c v) y := by
      rw [Inside,if_neg (by omega : ¬0<side L (c v))]
      refine by_axes s ?_ ?_ ?_ <;> (simp [y,va,vb,vd]; try omega)
    have eq := D.disjoint w v y ty wy vy
    rw [eq,va] at ha
    omega
  rw [InTile,if_pos pos] at hw
  have ha := hw s.a; have hb := hw s.b; have hd := hw s.d
  simp [x] at ha hb hd
  exact ⟨w,pos,by omega,by omega,by omega⟩

/-- Five given candidate up tiles cannot fill the two sides of a smallest corner.
The two outer noncorner up tiles must each be strictly longer than that corner,
and consequently overlap at the opposite corner of its forced down neighbor. -/
theorem obstruction (D : Dissection n L c) (s : Axes) {i u v : Fin n} (p : ℤ)
    (hp : 0<p) (sz : 2*p<L) (ik : side L (c i)=p) (ia : c i s.a=0) (ib : c i s.b=0)
    (uk : 0<side L (c u)) (ua : p≤c u s.a) (ub : c u s.b=0)
    (vk : 0<side L (c v)) (va : c v s.a=0) (vb : p≤c v s.b)
    (all : ∀ w, 0<side L (c w) → c w s.d=L-p ∨ p<c w s.a ∨ p<c w s.b ∨ w=u ∨ w=v) : False := by
  obtain ⟨t,tk,ta,tb,td⟩ := force_down D s p hp (by omega) (by
    intro w x ht xa ya xb yb sum cover
    by_contra! pos
    have positive : 0<side L (c w) := lt_of_le_of_ne pos (D.nonzero w).symm
    rw [InTile,if_pos positive] at cover
    have ha := cover s.a; have hb := cover s.b; have hd := cover s.d
    have total : total x=x s.a+x s.b+x s.d := by
      have e := side_axes (L:=L) s x
      unfold side at e; omega
    rcases all w positive with h|h|h|rfl|rfl <;> omega)
  obtain ⟨x,kx,xa,xb,xd⟩ := exposed D s hp sz tk ta tb td
  have xu : x=u := by rcases all x kx with h|h|h|h|rfl <;> first | assumption | omega
  subst x
  obtain ⟨y,ky,yb,ya,yd⟩ := exposed D s.swap hp sz tk tb ta td
  change c y s.b≤p at yb
  change c y s.a<p at ya
  change c y s.d≤L-2*p at yd
  have yv : y=v := by rcases all y ky with h|h|h|rfl|h <;> first | assumption | omega
  subst y
  have su := side_axes (L:=L) s (c u)
  have sv := side_axes (L:=L) s (c v)
  have un : side L (c u) ≠ p := by
    intro e; have eq := D.perfect (e.trans ik.symm); rw [eq,ia] at ua; omega
  have vn : side L (c v) ≠ p := by
    intro e; have eq := D.perfect (e.trans ik.symm); rw [eq,ib] at vb; omega
  let x := point s (8*p+1) (8*p+1) (8*(L-2*p)-2)
  have tx : total x=8*L := by simp [x]; ring
  have xu : Inside L (c u) x := by
    rw [Inside,if_pos uk]
    refine by_axes s ?_ ?_ ?_ <;> simp [x] <;> omega
  have xv : Inside L (c v) x := by
    rw [Inside,if_pos vk]
    refine by_axes s ?_ ?_ ?_ <;> simp [x] <;> omega
  have eq := D.disjoint u v x tx xu xv
  rw [eq,va] at ua
  omega
end PerfectGrid.Pocket
namespace PerfectGrid.Pocket
open PerfectGrid.Corners PerfectGrid.Incidence Finset
variable {n : ℕ} {L : ℤ} {c : Fin n → Point}

private theorem after_corner (D : Dissection n L c) (s : Axes) {i u : Fin n}
    (ci : Corner c L s.d i) (up : 0<side L (c u)) (ua : 0<c u s.a) (ub : c u s.b=0) :
    side L (c i)≤c u s.a := by
  by_contra! h
  let x := point s (8*c u s.a+2) 1 (8*(L-c u s.a)-3)
  have ia := ci.2 _ s.ad
  have ib := ci.2 _ s.bd
  have si := side_axes (L:=L) s (c i)
  have su := side_axes (L:=L) s (c u)
  have tx : total x=8*L := by simp [x]; ring
  have hi : Inside L (c i) x := by
    rw [Inside,if_pos ci.1]
    refine by_axes s ?_ ?_ ?_ <;> simp [x] <;> omega
  have hu : Inside L (c u) x := by
    rw [Inside,if_pos up]
    refine by_axes s ?_ ?_ ?_ <;> simp [x] <;> omega
  have eq := D.disjoint u i _ tx hu hi
  rw [eq,ia] at ua
  omega

private theorem corner_six (D : Dissection n L c) (hn : 2≤n) (s : Axes) {i j k : Fin n}
    (ci : Corner c L s.d i) (cj : Corner c L s.a j) (ck : Corner c L s.b k)
    (ij : side L (c i)<side L (c j)) (ik : side L (c i)<side L (c k)) :
    6≤(univ.filter fun w => 0<side L (c w)).card := by
  by_contra! small
  have pair := side_pair D hn s cj ck
  have jgap : side L (c j)+side L (c i)<L := by omega
  have kgap : side L (c k)+side L (c i)<L := by omega
  obtain ⟨u,up,ua,ud,ub⟩ := gap D hn s.flip cj ci jgap
  obtain ⟨v,vp,vb,vd,va⟩ := gap D hn s.swap.flip ck ci kgap
  change 0<c u s.a at ua
  change 0<c u s.d at ud
  change c u s.b=0 at ub
  change 0<c v s.b at vb
  change 0<c v s.d at vd
  change c v s.a=0 at va
  have ia := ci.2 _ s.ad
  have ib := ci.2 _ s.bd
  have jb := cj.2 _ s.ab.symm
  have jd := cj.2 _ s.ad.symm
  have ka := ck.2 _ s.ab
  have kd := ck.2 _ s.bd.symm
  have ja := corner_pos D hn cj
  have kb := corner_pos D hn ck
  have du := after_corner D s ci up ua ub
  have dv := after_corner D s.swap ci vp vb va
  change side L (c i)≤c v s.b at dv
  have ids : i≠j ∧ i≠k ∧ i≠u ∧ i≠v ∧ j≠k ∧ j≠u ∧ j≠v ∧ k≠u ∧ k≠v ∧ u≠v := by
    repeat' apply And.intro
    all_goals (rintro rfl; omega)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩ := ids
  let U : Finset (Fin n) := {i,j,k,u,v}
  have cardU : U.card=5 := by simp [U,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10]
  have subU : U ⊆ (univ.filter fun w => 0<side L (c w)) := by
    intro w hw; simp [U] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl <;> simp [ci.1,cj.1,ck.1,up,vp]
  have all (w : Fin n) (hw : 0<side L (c w)) : w∈U := by
    by_contra miss
    have incl : insert w U ⊆ (univ.filter fun w => 0<side L (c w)) :=
      insert_subset (by simp [hw]) subU
    have le := card_le_card incl
    rw [card_insert_of_notMem miss,cardU] at le
    omega
  have si := side_axes (L:=L) s (c i)
  have sj := side_axes (L:=L) s (c j)
  have sk := side_axes (L:=L) s (c k)
  apply obstruction D s (side L (c i)) ci.1 (by omega) rfl ia ib up du ub vp va dv
  intro w hw
  have which := all w hw
  simp [U] at which
  rcases which with rfl|rfl|rfl|rfl|rfl <;> first | simp | omega

/-- Every nontrivial perfect integer-grid dissection has at least six up tiles. -/
theorem six_up (D : Dissection n L c) (hn : 2≤n) :
    6≤(univ.filter fun w => 0<side L (c w)).card := by
  let s : Axes := ⟨0,1,2,by decide,by decide,by decide⟩
  obtain ⟨i,hi⟩ := corner_exists D s
  obtain ⟨j,hj⟩ := corner_exists D s.rot
  obtain ⟨k,hk⟩ := corner_exists D s.rot.rot
  change Corner c L s.b j at hj
  change Corner c L s.d k at hk
  have ij : side L (c i) ≠ side L (c j) := fun e => distinct_corner D hn s.ab hi hj (D.perfect e)
  have ik : side L (c i) ≠ side L (c k) := fun e => distinct_corner D hn s.ad hi hk (D.perfect e)
  have jk : side L (c j) ≠ side L (c k) := fun e => distinct_corner D hn s.bd hj hk (D.perfect e)
  by_cases a : side L (c i)<side L (c j)
  · by_cases b : side L (c i)<side L (c k)
    · exact corner_six D hn s.rot hi hj hk a b
    · exact corner_six D hn s hk hi hj (by omega) (by omega)
  · by_cases b : side L (c j)<side L (c k)
    · exact corner_six D hn s.rot.rot hj hk hi b (by omega)
    · exact corner_six D hn s hk hi hj (by omega) (by omega)

theorem nine_le_grid (D : Dissection n L c) (hn : 2≤n) : 9≤n := by
  let U := univ.filter fun i => 0<side L (c i)
  let V := univ.filter fun i => side L (c i)<0
  have sep : Disjoint U V := by
    apply disjoint_left.mpr
    intro i hu hv; simp [U] at hu; simp [V] at hv; omega
  have both : U.card+V.card≤n := by
    simpa only [card_union_of_disjoint sep,Fintype.card_fin] using card_le_univ (U∪V)
  have u : 6≤U.card := six_up D hn
  have v : 3≤V.card := three_down_grid D hn
  omega
end PerfectGrid.Pocket


/-! A finite dissection of an equilateral triangle into nonoverlapping equilateral faces
has a horizontal side in each tile whenever the outer triangle has a horizontal side. -/


namespace EquilateralDirection
noncomputable section
open ComplexConjugate
abbrev Plane := EuclideanSpace ℝ (Fin 2)

def zcoord (p : Plane) : ℂ := ⟨p 0,p 1⟩

theorem edge_normSq (p q : Plane) : Complex.normSq (zcoord p-zcoord q) = dist p q ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
  simp [Complex.normSq_apply,zcoord,Real.dist_eq,pow_two]

/-- Consecutive oriented sides of an equilateral triangle differ by a cube root
of unity. Cubing consequently identifies the three side directions. -/
theorem consecutive_cubes (a b : ℂ) (ha : a ≠ 0)
    (hab : Complex.normSq a = Complex.normSq b)
    (hs : Complex.normSq (a+b) = Complex.normSq a) : a^3=b^3 := by
  have h₁ : a*conj a=b*conj b := by simpa only [Complex.mul_conj] using congrArg (fun r : ℝ => (r : ℂ)) hab
  have h₂ : (a+b)*(conj a+conj b)=a*conj a := by
    simpa only [←map_add, Complex.mul_conj] using congrArg (fun r : ℝ => (r : ℂ)) hs
  have hp : (a^2+a*b+b^2)*conj a=0 := by
    linear_combination b*h₂ + (a+b)*h₁
  have hc : conj a ≠ 0 := by simpa using ha
  have hz := (mul_eq_zero.mp hp).resolve_right hc
  linear_combination (a-b)*hz

theorem triangle_cubes (p q r : Plane) {s : ℝ} (hs : 0<s)
    (hpq : dist p q=s) (hqr : dist q r=s) (hrp : dist r p=s) :
    (zcoord q-zcoord p)^3=(zcoord r-zcoord q)^3 ∧
    (zcoord r-zcoord q)^3=(zcoord p-zcoord r)^3 := by
  have step (u v w : Plane) (hu : dist u v=s) (hv : dist v w=s) (hw : dist w u=s) :
      (zcoord v-zcoord u)^3=(zcoord w-zcoord v)^3 := by
    have n : Complex.normSq (zcoord v-zcoord u)=s^2 := by rw [edge_normSq,dist_comm,hu]
    apply consecutive_cubes
    · intro h; rw [h,Complex.normSq_zero] at n; nlinarith
    · rw [n,edge_normSq,dist_comm,hv]
    · rw [show zcoord v-zcoord u+(zcoord w-zcoord v)=zcoord w-zcoord u by ring,edge_normSq,hw,n]
  exact ⟨step _ _ _ hpq hqr hrp,step _ _ _ hqr hrp hpq⟩

/-- A real axis gives exactly the slopes 0 and ±√3 when the cube lies on the axis. -/
theorem cube_real_directions (z : ℂ) (h : (z^3).im=0) :
    z.im=0 ∨ z.im=Real.sqrt 3*z.re ∨ z.im= -Real.sqrt 3*z.re := by
  have hk : Real.sqrt 3^2=3 := Real.sq_sqrt (by norm_num)
  have prod : z.im*(z.im-Real.sqrt 3*z.re)*(z.im+Real.sqrt 3*z.re)=0 := by
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_im, Complex.mul_re] at h
    linear_combination -h - z.im*z.re^2*hk
  rcases mul_eq_zero.mp prod with e|e
  · rcases mul_eq_zero.mp e with e|e
    · exact Or.inl e
    · exact Or.inr (Or.inl (sub_eq_zero.mp e))
  · exact Or.inr (Or.inr (by linarith))

end
end EquilateralDirection


namespace EquilateralDirection
open Set

/-- In a finite closed cover of a preconnected set, a label common to every
pair that meet on the set is common to every member that touches the set. -/
theorem sameLabel {X I C : Type*} [TopologicalSpace X] [Finite I]
    (tiles : I → Set X) (label : I → C) {domain : Set X}
    (conn : IsPreconnected domain) (closed : ∀ i, IsClosed (tiles i))
    (cover : domain ⊆ ⋃ i, tiles i) (hit : ∀ i, (domain ∩ tiles i).Nonempty)
    (agree : ∀ p ∈ domain, ∀ i j, p ∈ tiles i → p ∈ tiles j → label i = label j) :
    ∀ i j, label i = label j := by
  classical
  intro i j
  by_contra ne
  let U := ⋃ k : {k // label k=label i}, tiles k
  let V := ⋃ k : {k // label k≠label i}, tiles k
  have uclosed : IsClosed U := isClosed_iUnion_of_finite fun k => closed k
  have vclosed : IsClosed V := isClosed_iUnion_of_finite fun k => closed k
  have each (p : X) (hp : p∈domain) : p∈U ∨ p∈V := by
    obtain ⟨k,hk⟩ := mem_iUnion.mp (cover hp)
    by_cases e : label k=label i
    · exact Or.inl (mem_iUnion.mpr ⟨⟨k,e⟩,hk⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k,e⟩,hk⟩)
  have apart (p : X) (hp : p∈domain) (hu : p∈U) (hv : p∈V) : False := by
    obtain ⟨k,hk⟩ := mem_iUnion.mp hu
    obtain ⟨l,hl⟩ := mem_iUnion.mp hv
    exact l.property ((agree p hp _ _ hk hl).symm.trans k.property)
  obtain ⟨p,pD,pi⟩ := hit i
  obtain ⟨q,qD,qj⟩ := hit j
  have pu : p∈U := mem_iUnion.mpr ⟨⟨i,rfl⟩,pi⟩
  have qv : q∈V := mem_iUnion.mpr ⟨⟨j,Ne.symm ne⟩,qj⟩
  have split : domain ⊆ Uᶜ ∪ Vᶜ := by
    intro x hx
    by_cases xu : x∈U
    · exact Or.inr (apart x hx xu)
    · exact Or.inl xu
  obtain ⟨x,xD,xu,xv⟩ := conn Uᶜ Vᶜ uclosed.isOpen_compl vclosed.isOpen_compl split
    ⟨q,qD,fun qu => apart q qD qu qv⟩ ⟨p,pD,apart p pD pu⟩
  exact (each x xD).elim xu xv

/-- Distinct labels whose tiles meet at only finitely many points have equal
labels on every overlap outside a single finite exceptional set. -/
theorem finite_exception {X I C : Type*} [Finite I] (tiles : I → Set X) (label : I → C)
    (cross : ∀ i j, label i ≠ label j → (tiles i ∩ tiles j).Finite) :
    ∃ bad : Set X, bad.Finite ∧ ∀ p ∉ bad, ∀ i j, p∈tiles i → p∈tiles j → label i=label j := by
  classical
  let pairs (i j : I) : Set X := if label i=label j then ∅ else tiles i∩tiles j
  refine ⟨⋃ i, ⋃ j, pairs i j,Set.finite_iUnion (fun i => Set.finite_iUnion (fun j => ?_)),?_⟩
  · dsimp [pairs]; split_ifs with h
    · exact finite_empty
    · exact cross i j h
  · intro p hp i j a b
    by_contra ne
    apply hp
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,by simpa [pairs, ne] using And.intro a b⟩⟩

end EquilateralDirection

namespace EquilateralDirection

/-- At least one of the three sides is horizontal once their common cubed
edge vector is real in the frame chosen for the outer triangle. -/
theorem has_horizontal (p q r : Plane) {s : ℝ} (hs : 0<s)
    (hpq : dist p q=s) (hqr : dist q r=s) (hrp : dist r p=s)
    (realCube : ((zcoord q-zcoord p)^3).im=0) :
    (zcoord q-zcoord p).im=0 ∨ (zcoord r-zcoord q).im=0 ∨ (zcoord p-zcoord r).im=0 := by
  set a := zcoord q-zcoord p
  set b := zcoord r-zcoord q
  set c := zcoord p-zcoord r
  have hnorm (x : ℂ) (hx : (x^3).im=0) (h : x.im≠0) : 4*x.im^2=3*Complex.normSq x := by
    have e := cube_real_directions x hx
    rcases e with z|e|e
    · exact (h z).elim
    all_goals
      rw [Complex.normSq_apply,e]
      nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤3),
        show (Real.sqrt 3*x.re)^2=3*x.re^2 by rw [mul_pow,Real.sq_sqrt (by norm_num)]]
  rcases triangle_cubes p q r hs hpq hqr hrp with ⟨h₁,h₂⟩
  change a^3=b^3 at h₁
  change b^3=c^3 at h₂
  change (a^3).im=0 at realCube
  by_contra! bad
  obtain ⟨az,bz,cz⟩ := bad
  have hA := hnorm a realCube az
  have hB := hnorm b (by rwa [←h₁]) bz
  have hC := hnorm c (by rwa [←h₂,←h₁]) cz
  have nA : Complex.normSq a=s^2 := by change Complex.normSq (zcoord q-zcoord p) = _; rw [edge_normSq,dist_comm,hpq]
  have nB : Complex.normSq b=s^2 := by change Complex.normSq (zcoord r-zcoord q) = _; rw [edge_normSq,dist_comm,hqr]
  have nC : Complex.normSq c=s^2 := by change Complex.normSq (zcoord p-zcoord r) = _; rw [edge_normSq,dist_comm,hrp]
  have sum : a.im+b.im+c.im=0 := by simp [a,b,c]
  have sign (x y : ℝ) (h : x^2=y^2) : x=y ∨ x= -y := by
    have h' : (x-y)*(x+y)=0 := by nlinarith
    exact (mul_eq_zero.mp h').imp sub_eq_zero.mp (by intro e; linarith)
  rcases sign a.im b.im (by linarith) with h|h <;>
    rcases sign a.im c.im (by linarith) with k|k <;> apply az <;> linarith
end EquilateralDirection


namespace EquilateralDirection
open Set
noncomputable section

def direction (a : ℂ) : Set ℂ := Set.range fun t : ℝ => (t:ℂ)*a^3

theorem direction_scale (a : ℂ) (t : ℝ) (ht : t≠0) : direction ((t:ℂ)*a)=direction a := by
  ext z
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨k*t^3,by push_cast; ring⟩
  · rintro ⟨k,rfl⟩
    refine ⟨k/t^3,?_⟩
    push_cast
    have htc : (t:ℂ) ≠ 0 := by exact_mod_cast ht
    field_simp [htc]

theorem coord_injective : Function.Injective zcoord := by
  intro x y h
  ext i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

theorem coord_affine (p q : Plane) (a b : ℝ) :
    zcoord (a • p + b • q) = (a:ℂ)*zcoord p+(b:ℂ)*zcoord q := by
  apply Complex.ext <;> simp [zcoord]

theorem segment_param (p q x : Plane) (hx : x∈segment ℝ p q) :
    ∃ k : ℝ, zcoord x=zcoord p+(k:ℂ)*(zcoord q-zcoord p) := by
  obtain ⟨a,b,_,_,hab,rfl⟩ := hx
  refine ⟨b,?_⟩
  rw [coord_affine]
  have h : (a:ℂ)+(b:ℂ)=1 := by exact_mod_cast hab
  linear_combination zcoord p * h

theorem direction_of_two_points (p q x y : Plane) (hxy : x≠y)
    (hx : x∈segment ℝ p q) (hy : y∈segment ℝ p q) :
    direction (zcoord y-zcoord x)=direction (zcoord q-zcoord p) := by
  obtain ⟨a,ha⟩ := segment_param p q x hx
  obtain ⟨b,hb⟩ := segment_param p q y hy
  have eqn : zcoord y-zcoord x=((b-a:ℝ):ℂ)*(zcoord q-zcoord p) := by rw [ha,hb]; push_cast; ring
  have nonzero : b-a≠0 := by
    intro h; rw [h,Complex.ofReal_zero,zero_mul] at eqn
    exact hxy ((coord_injective (sub_eq_zero.mp eqn)).symm)
  rw [eqn,direction_scale _ _ nonzero]

/-- Two edges of different cubic directions have at most one common point. -/
theorem side_inter_subsingleton (p q r s : Plane)
    (diff : direction (zcoord q-zcoord p)≠direction (zcoord s-zcoord r)) :
    (segment ℝ p q ∩ segment ℝ r s).Subsingleton := by
  intro x hx y hy
  by_contra h
  exact diff ((direction_of_two_points p q x y h hx.1 hy.1).symm.trans
    (direction_of_two_points r s x y h hx.2 hy.2))
end
end EquilateralDirection

namespace EquilateralDirection.Model
open Set
abbrev P := ℝ × ℝ

def points (L : ℝ) : Set P := {x | 0≤x.1 ∧ 0≤x.2 ∧ x.1+x.2≤L}
def strict (L : ℝ) : Set P := {x | 0<x.1 ∧ 0<x.2 ∧ x.1+x.2<L}
def edges (L : ℝ) : Fin 3 → P × P :=
  ![((0,0),(L,0)),((L,0),(0,L)),((0,L),(0,0))]

theorem closed (L : ℝ) : IsClosed (points L) :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))

theorem strict_interior (L : ℝ) : strict L ⊆ interior (points L) := by
  have h : IsOpen (strict L) := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
  apply h.interior_eq.symm.subset.trans
  apply interior_mono
  exact fun _ hx => ⟨hx.1.le,hx.2.1.le,hx.2.2.le⟩

theorem interior_nonempty {L : ℝ} (hL : 0<L) : (interior (points L)).Nonempty := by
  refine ⟨(L/3,L/3),strict_interior L ?_⟩
  change 0<L/3 ∧ 0<L/3 ∧ L/3+L/3<L
  exact ⟨by linarith,by linarith,by linarith⟩

theorem regular {L : ℝ} (hL : 0<L) : points L ⊆ closure (interior (points L)) := by
  have cv : Convex ℝ (points L) := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨hx1,hx2,hx3⟩; rcases hy with ⟨hy1,hy2,hy3⟩
    change 0≤a*x.1+b*y.1 ∧ 0≤a*x.2+b*y.2 ∧ (a*x.1+b*y.1)+(a*x.2+b*y.2)≤L
    refine ⟨by positivity,by positivity,?_⟩
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hx3),mul_nonneg hb (sub_nonneg.mpr hy3),
      congrArg (fun z : ℝ => z*L) hab]
  rw [cv.closure_interior_eq_closure_of_nonempty_interior (interior_nonempty hL)]
  exact subset_closure

theorem boundary {L : ℝ} (hL : 0<L) (x : P) (hx : x∈points L) (hi : x∉interior (points L)) :
    ∃ k, x∈segment ℝ (edges L k).1 (edges L k).2 := by
  obtain ⟨a,b,c⟩ := hx
  have h := hL.ne'
  by_cases b0 : x.2=0
  · refine ⟨0,1-x.1/L,x.1/L,by rw [sub_nonneg,div_le_one hL]; linarith,
      div_nonneg a hL.le,by ring,?_⟩
    apply Prod.ext
    · change (1-x.1/L)*0+(x.1/L)*L=x.1; field_simp; ring
    · change (1-x.1/L)*0+(x.1/L)*0=x.2; simp [b0]
  by_cases a0 : x.1=0
  · refine ⟨2,x.2/L,1-x.2/L,div_nonneg b hL.le,
      by rw [sub_nonneg,div_le_one hL]; linarith,by ring,?_⟩
    apply Prod.ext
    · change x.2/L*0+(1-x.2/L)*0=x.1; simp [a0]
    · change x.2/L*L+(1-x.2/L)*0=x.2; field_simp; ring
  have eqn : x.1+x.2=L := by
    by_contra ne
    exact hi (strict_interior L ⟨lt_of_le_of_ne' a a0,lt_of_le_of_ne' b b0,lt_of_le_of_ne c ne⟩)
  refine ⟨1,x.1/L,x.2/L,div_nonneg a hL.le,div_nonneg b hL.le,by rw [←add_div,eqn,div_self h],?_⟩
  apply Prod.ext
  · change x.1/L*L+x.2/L*0=x.1; field_simp; ring
  · change x.1/L*0+x.2/L*L=x.2; field_simp; ring
end EquilateralDirection.Model

namespace EquilateralDirection.Model
open Set

theorem points_infinite {L : ℝ} (hL : 0<L) : (points L).Infinite := by
  intro hf
  apply Set.Icc_infinite hL
  apply (hf.image Prod.fst).subset
  rintro u ⟨a,b⟩
  exact ⟨(u,0),⟨a,le_rfl,by simpa using b⟩,rfl⟩

theorem complement_infinite (L : ℝ) : (points L)ᶜ.Infinite := by
  intro hf
  apply Set.Icc_infinite (show (-2:ℝ)< -1 by norm_num)
  apply (hf.image Prod.fst).subset
  rintro u ⟨_,b⟩
  exact ⟨(u,0),fun h => (not_le_of_gt (by linarith : u<0)) h.1,rfl⟩
end EquilateralDirection.Model

namespace EquilateralDirection
open Set
noncomputable section

/-- A closed planar cell whose boundary is covered by parallel-direction-class
segments. This also covers the unbounded complementary cell of the outer face. -/
structure Cell where
  points : Set Plane
  ends : Fin 3 → Plane × Plane
  dir : Set ℂ
  sides : ∀ k, direction (zcoord (ends k).2-zcoord (ends k).1)=dir
  closed : IsClosed points
  regular : points ⊆ closure (interior points)
  boundary : ∀ x∈points, x∉interior points → ∃ k, x∈segment ℝ (ends k).1 (ends k).2

theorem outside_interior {S T : Set Plane} (reg : T⊆closure (interior T))
    (diff : Disjoint (interior S) (interior T)) {p : Plane} (hp : p∈T) : p∉interior S := by
  intro h
  obtain ⟨x,hi,hj⟩ := (mem_closure_iff.1 (reg hp)) (interior S) isOpen_interior h
  exact Set.disjoint_left.mp diff hi hj

/-- Two cells whose open interiors are disjoint and cubic directions differ
meet in no more than the finite union of the nine edge pair intersections. -/
theorem cell_inter_finite (S T : Cell) (hi : Disjoint (interior S.points) (interior T.points))
    (hd : S.dir≠T.dir) : (S.points ∩ T.points).Finite := by
  let I (i j : Fin 3) := segment ℝ (S.ends i).1 (S.ends i).2 ∩ segment ℝ (T.ends j).1 (T.ends j).2
  have f : (⋃ i, ⋃ j, I i j).Finite := Set.finite_iUnion (fun i => Set.finite_iUnion (fun j =>
    (side_inter_subsingleton _ _ _ _ (by simpa [S.sides,T.sides] using hd)).finite))
  apply f.subset
  rintro p ⟨pS,pT⟩
  obtain ⟨i,ai⟩ := S.boundary _ pS (outside_interior T.regular hi pT)
  obtain ⟨j,aj⟩ := T.boundary _ pT (outside_interior S.regular hi.symm pS)
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,ai,aj⟩⟩

/-- The closed exterior has the same boundary segments and direction as the
original cell. -/
def Cell.exterior (c : Cell) : Cell where
  points := (interior c.points)ᶜ
  ends := c.ends
  dir := c.dir
  sides := c.sides
  closed := isOpen_interior.isClosed_compl
  regular := by
    rw [interior_compl,closure_compl]
    exact compl_subset_compl.mpr (interior_mono (closure_minimal interior_subset c.closed))
  boundary := by
    intro x out nonint
    have incl : x∈closure (interior c.points) := by
      rw [interior_compl] at nonint
      simpa using nonint
    exact c.boundary x (closure_minimal interior_subset c.closed incl) out
end
end EquilateralDirection

namespace EquilateralDirection
open Set
noncomputable section
/-- A finite closed polygonal cover of the plane by cells with three edges in
a single direction class cannot contain cells of different direction classes.
The closed exterior of an outer triangle is allowed as one of the cells. -/
theorem plane_cover_alignment {I : Type*} [Finite I] (t : I → Cell)
    (cover : ∀ p : Plane, ∃ i, p ∈ (t i).points)
    (inh : ∀ i, (t i).points.Infinite)
    (disj : ∀ i j, i ≠ j → Disjoint (interior (t i).points) (interior (t j).points)) :
    ∀ i j, (t i).dir=(t j).dir := by
  classical
  obtain ⟨bad,fin,off⟩ := finite_exception (fun i => (t i).points) (fun i => (t i).dir)
    (fun i j ne => cell_inter_finite _ _ (disj i j (fun eq => ne (congrArg (fun k => (t k).dir) eq))) ne)
  have rank : 1 < Module.rank ℝ Plane := by
    rw [←Module.finrank_eq_rank]
    norm_num [Plane,finrank_euclideanSpace_fin]
  apply sameLabel (domain := badᶜ) _ _ (fin.countable.isConnected_compl_of_one_lt_rank rank).isPreconnected
    (fun i => (t i).closed) (fun p _ => mem_iUnion.mpr (cover p)) _ off
  intro i
  by_contra h
  apply inh i
  apply fin.subset
  intro x hx
  by_contra outside
  exact h ⟨x,outside,hx⟩
end
end EquilateralDirection

namespace EquilateralDirection
open Set
noncomputable section

theorem tiling_alignment {I : Type*} [Finite I] (t : I → Cell) (outer : Cell)
    (cover : (⋃ i, (t i).points) = outer.points)
    (inh : ∀ i, (t i).points.Infinite) (out : outer.exterior.points.Infinite)
    (disj : ∀ i j, i ≠ j → Disjoint (interior (t i).points) (interior (t j).points)) :
    ∀ i, (t i).dir = outer.dir := by
  classical
  let aug : Option I → Cell := fun u => u.elim outer.exterior t
  have into (i : I) : (t i).points ⊆ outer.points := by
    rw [←cover]; exact subset_iUnion (fun j => (t j).points) i
  have opposite (i : I) : Disjoint (interior outer.exterior.points) (interior (t i).points) := by
    apply disjoint_left.mpr
    intro p hout hin
    exact interior_subset hout (interior_mono (into i) hin)
  have ac (p : Plane) : ∃ i, p∈(aug i).points := by
    by_cases h : p∈interior outer.points
    · have h' : p∈outer.points := interior_subset h
      rw [←cover] at h'
      obtain ⟨i,hi⟩ := mem_iUnion.mp h'
      exact ⟨some i,hi⟩
    · exact ⟨none,h⟩
  have ad (i j : Option I) (ne : i≠j) : Disjoint (interior (aug i).points) (interior (aug j).points) := by
    cases i with
    | none => cases j with
              | none => exact (ne rfl).elim
              | some j => exact opposite j
    | some i => cases j with
                | none => exact (opposite i).symm
                | some j => exact disj _ _ fun h => ne (congrArg some h)
  have ai (i) : (aug i).points.Infinite := by cases i with | none => exact out | some i => exact inh i
  exact fun i => plane_cover_alignment aug ac ai ad (some i) none
end
end EquilateralDirection


namespace EquilateralDirection
open Set
noncomputable section
abbrev Triple (p q r : Plane) : Fin 3 → Plane × Plane := ![(p,q),(q,r),(r,p)]

/-- Form a polygon cell by transporting the standard closed triangle, keeping
both its topology and the affine geometry of each boundary segment. -/
def chartCell {L : ℝ} (hL : 0<L) (A : Model.P ≃ᵃ[ℝ] Plane) (H : Model.P ≃ₜ Plane)
    (AH : ∀ x, A x=H x) (p q r : Plane)
    (v0 : A (0,0)=p) (v1 : A (L,0)=q) (v2 : A (0,L)=r)
    (d1 : dist p q=L) (d2 : dist q r=L) (d3 : dist r p=L) : Cell where
  points := H '' Model.points L
  ends := Triple p q r
  dir := direction (zcoord q-zcoord p)
  sides := by
    rcases triangle_cubes p q r hL d1 d2 d3 with ⟨eq1,eq2⟩
    intro k
    fin_cases k
    · rfl
    · change Set.range (fun t : ℝ => (t:ℂ)*(zcoord r-zcoord q)^3)=_
      rw [←eq1]; rfl
    · change Set.range (fun t : ℝ => (t:ℂ)*(zcoord p-zcoord r)^3)=_
      rw [←eq2,←eq1]; rfl
  closed := H.isClosedMap _ (Model.closed L)
  regular := by
    rw [←H.image_interior,←H.image_closure]
    exact image_mono (Model.regular hL)
  boundary := by
    rintro _ ⟨x,hx,rfl⟩ hi
    have raw : x∉interior (Model.points L) := by
      intro a; apply hi; rw [←H.image_interior]; exact ⟨x,a,rfl⟩
    obtain ⟨k,hk⟩ := Model.boundary hL _ hx raw
    refine ⟨k,?_⟩
    have sm : A x∈segment ℝ (A (Model.edges L k).1) (A (Model.edges L k).2) := by
      have am : A.toAffineMap x∈A.toAffineMap '' segment ℝ (Model.edges L k).1 (Model.edges L k).2 := ⟨x,hk,rfl⟩
      change A.toAffineMap x∈segment ℝ (A.toAffineMap (Model.edges L k).1) (A.toAffineMap (Model.edges L k).2)
      simpa only [image_segment] using am
    rw [←AH]
    fin_cases k
    all_goals simpa [Model.edges,Triple,v0,v1,v2] using sm

theorem horizontal_of_dir_eq (p q r u v : Plane) {L : ℝ} (hL : 0<L)
    (d1 : dist p q=L) (d2 : dist q r=L) (d3 : dist r p=L)
    (dir : direction (zcoord q-zcoord p)=direction (zcoord v-zcoord u)) (y : u 1=v 1) :
    p 1=q 1 ∨ q 1=r 1 ∨ r 1=p 1 := by
  have h : (zcoord q-zcoord p)^3 ∈ direction (zcoord v-zcoord u) := by
    rw [←dir]; exact ⟨1,by simp⟩
  obtain ⟨c,hc⟩ := h
  have realVal : zcoord v-zcoord u = ((v 0-u 0:ℝ):ℂ) := by
    apply Complex.ext <;> simp [zcoord,y]
  have cubeReal : ((zcoord q-zcoord p)^3).im=0 := by rw [←hc,realVal]; norm_cast
  rcases has_horizontal p q r hL d1 d2 d3 cubeReal with h|h|h
  · exact Or.inl (sub_eq_zero.mp h).symm
  · exact Or.inr (Or.inl (sub_eq_zero.mp h).symm)
  · exact Or.inr (Or.inr (sub_eq_zero.mp h).symm)
end
end EquilateralDirection

namespace EquilateralDirection
open Set
noncomputable section

theorem face (p q r : Plane) {L : ℝ} (hL : 0<L)
    (d1 : dist p q=L) (d2 : dist q r=L) (d3 : dist r p=L) :
    ∃ c : Cell, c.points=convexHull ℝ {p,q,r} ∧ c.dir=direction (zcoord q-zcoord p) ∧
      c.points.Infinite ∧ c.exterior.points.Infinite := by
  obtain ⟨E,e1,e2,_⟩ := EquilateralChart.for_vertices p q r L hL d1 d2 d3
  let A := E.toLinearEquiv.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ Plane p)
  let H := E.toHomeomorph.trans (Homeomorph.addRight p)
  have ah (v) : A v=H v := by change p+E v=E v+p; rw [add_comm]
  have v0 : A (0,0)=p := by rw [ah]; change E 0+p=p; simp
  have v1 : A (L,0)=q := by rw [ah]; exact e1
  have v2 : A (0,L)=r := by rw [ah]; exact e2
  let c := chartCell hL A H ah p q r v0 v1 v2 d1 d2 d3
  have hModel : Model.points L=convexHull ℝ {(0,0),(L,0),(0,L)} := by
    simpa [Model.points,LatticeMoments.Tile.region,LatticeMoments.contains,LatticeMoments.A,
      LatticeMoments.B,LatticeMoments.C,LatticeMoments.outer,hL] using
      LatticeMoments.hull_of_region (LatticeMoments.outer L) hL.ne'
  have coeEq : (H : Model.P → Plane) = (A.toAffineMap : Model.P → Plane) := funext (fun x => (ah x).symm)
  refine ⟨c,?_,rfl,(Model.points_infinite hL).image H.injective.injOn,?_⟩
  · change H '' Model.points L= _
    rw [coeEq,hModel,AffineMap.image_convexHull]
    simp only [Set.image_insert_eq,Set.image_singleton]
    change convexHull ℝ {A (0,0),A (L,0),A (0,L)}=_
    rw [v0,v1,v2]
  · apply ((Model.complement_infinite L).image H.injective.injOn).mono
    rintro _ ⟨x,hx,rfl⟩ hi
    change H x∈interior (H '' Model.points L) at hi
    obtain ⟨y,hy,eqn⟩ := interior_subset hi
    exact hx (H.injective eqn ▸ hy)
end
end EquilateralDirection

namespace EquilateralDirection
open Set
open OMA.S_oeis_a290653 (IsEquilateralTriangle)
noncomputable section

/-- A finite dissection into equilateral faces with disjoint interiors has a
horizontal side on every tile whenever the outer triangle has a horizontal side.
The statement quantifies over all presentations of the queried tile. -/
theorem horizontal_dissection {n : ℕ} (P Q R : Plane) {L : ℝ} (hL : 0<L)
    (d1 : dist P Q=L) (d2 : dist Q R=L) (d3 : dist R P=L) (horizontal : P 1=Q 1)
    (side : Fin n → ℕ) (T : Fin n → Set Plane)
    (tiles : ∀ j, IsEquilateralTriangle (side j) (T j))
    (cover : (⋃ j,T j)=convexHull ℝ {P,Q,R})
    (disj : ∀ i j,i≠j→Disjoint (interior (T i)) (interior (T j)))
    (i : Fin n) (a b c : Plane) (dab : dist a b=side i) (dbc : dist b c=side i)
    (dca : dist c a=side i) (eqT : T i=convexHull ℝ {a,b,c}) :
    a 1=b 1 ∨ b 1=c 1 ∨ c 1=a 1 := by
  classical
  obtain ⟨out,outEq,outDir,_,outInf⟩ := face P Q R hL d1 d2 d3
  have for_each (j : Fin n) : ∃ t : Cell, t.points=T j ∧ t.points.Infinite ∧
      (j=i → t.dir=direction (zcoord b-zcoord a)) := by
    by_cases e : j=i
    · subst j
      obtain ⟨t,tR,tD,tInf,_⟩ := face a b c (tiles i).1 dab dbc dca
      exact ⟨t,tR.trans eqT.symm,tInf,fun _ => tD⟩
    · obtain ⟨hs,p,q,r,hpq,hqr,hrp,region⟩ := tiles j
      obtain ⟨t,tR,_,tInf,_⟩ := face p q r hs hpq hqr hrp
      exact ⟨t,tR.trans region.symm,tInf,fun h => (e h).elim⟩
  choose t reg inf dir using for_each
  have aligned := tiling_alignment t out (by simpa only [reg,outEq] using cover) inf outInf
    (by simpa only [reg] using disj) i
  exact horizontal_of_dir_eq a b c P Q (tiles i).1 dab dbc dca
    ((dir i rfl).symm.trans (aligned.trans outDir)) horizontal
end
end EquilateralDirection

namespace EquilateralDirection
open OMA.S_oeis_a290653
open EquilateralDissection (embed)
noncomputable section

theorem horizontalAlignment :
  ∀ {n : ℕ} {L : ℝ}, 0<L → ∀ (side : Fin n → ℕ) (T : Fin n → Set Plane),
    (∀ i, IsEquilateralTriangle (side i) (T i)) →
    ((⋃ i, T i) = convexHull ℝ {0,embed (L,0),embed (0,L)}) →
    (∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j))) →
    ∀ i (a b c : Plane), dist a b=side i → dist b c=side i → dist c a=side i →
      T i=convexHull ℝ {a,b,c} → a 1=b 1 ∨ b 1=c 1 ∨ c 1=a 1 := by
  intro n L hL side T faces cover disj i a b c hab hbc hca region
  let v : ℝ×ℝ := (L,0)
  let w : ℝ×ℝ := (0,L)
  have metric (x y : ℝ×ℝ) (k : EquilateralChart.Q x y=L^2) : dist (embed x) (embed y)=L := by
    have z := (EquilateralChart.embed_Q x y).trans k
    nlinarith [dist_nonneg (x:=embed x) (y:=embed y)]
  have a1 : dist (0:Plane) (embed v)=L := by
    simpa only [map_zero] using metric 0 v (by simp [v,EquilateralChart.Q])
  have a2 : dist (embed v) (embed w)=L := metric v w (by simp [v,w,EquilateralChart.Q]; ring)
  have a3 : dist (embed w) (0:Plane)=L := by
    simpa only [map_zero] using metric w 0 (by simp [w,EquilateralChart.Q])
  apply horizontal_dissection 0 (embed v) (embed w) hL a1 a2 a3 _ side T faces cover disj
    i a b c hab hbc hca region
  change (0:ℝ) = 0*Real.sqrt 3/2
  ring
end
end EquilateralDirection


namespace LatticeMoments
noncomputable section
open Classical Set
theorem aligned_grid {n : ℕ} (hn : 2≤n) {L : ℝ} (hL : 0<L) (s : Fin n → Tile)
    (hk : ∀ i, ∃ k : ℤ, (s i).k=k) (hnz : ∀ i, (s i).k≠0)
    (hcov : (⋃ i, (s i).region) = (outer L).region)
    (hd : ∀ i j, i≠j → Disjoint (interior (s i).region) (interior (s j).region))
    (hp : ∀ i j, i≠j → ∀ v : Plane, (s j).region ≠ (fun z => z+v) '' (s i).region) :
    ∃ M : ℤ, ∃ c : Fin n → PerfectGrid.Point, PerfectGrid.Dissection n M c ∧ 9≤n := by
  obtain ⟨⟨M,hM⟩,ha⟩ := integral_anchors_of_tiling hL (tiling_of_regions hcov hd) hk hnz
  choose a ha' using fun i => (ha i).1
  choose b hb' using fun i => (ha i).2
  choose k hk' using hk
  let z : Fin n → EquilateralDissection.Tile := fun i => ⟨a i,b i,k i⟩
  have reg (i : Fin n) : (z i).region = (s i).region := by
    ext p
    rw [EquilateralDissection.mem_region]
    change _ ↔ contains (s i) p
    simp [z,contains,ha' i,hb' i,hk' i]
  have outerReg : (⟨0,0,M⟩ : EquilateralDissection.Tile).region=(outer L).region := by
    ext p; rw [EquilateralDissection.mem_region]
    change _ ↔ contains (outer L) p
    simp [outer,contains,hM]
  have hcZ : (⋃ i, (z i).region)=(⟨0,0,M⟩ : EquilateralDissection.Tile).region := by
    simpa only [reg,outerReg] using hcov
  have hdZ : ∀ i j, i≠j → Disjoint (interior (z i).region) (interior (z j).region) := by
    simpa only [reg] using hd
  have hpZ : ∀ i j, i≠j → ∀ v : Plane, (z j).region ≠ (fun p => p+v) '' (z i).region := by
    simpa only [reg] using hp
  have hm : 0<M := by exact_mod_cast hM ▸ hL
  have nz (i : Fin n) : (z i).k≠0 := by
    change k i≠0
    exact_mod_cast (show (k i:ℝ)≠0 from hk' i ▸ hnz i)
  have D := PerfectGrid.grid_of_regions hm z nz hcZ hdZ hpZ
  exact ⟨M,_,D,PerfectGrid.Pocket.nine_le_grid D hn⟩

theorem grid_for_horizontal_hulls {n : ℕ} (hn : 2≤n) {L : ℝ} (hL : 0<L)
    (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (hfaces : ∀ i, ∃ p q r : Plane, 0<side i ∧
      (p.2=q.2 ∨ q.2=r.2 ∨ r.2=p.2) ∧ normSq p q=(side i:ℝ)^2 ∧
      normSq q r=(side i:ℝ)^2 ∧ normSq r p=(side i:ℝ)^2 ∧ T i=convexHull ℝ {p,q,r})
    (hcov : (⋃ i, T i) = convexHull ℝ {(0,0),(L,0),(0,L)})
    (hd : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (hp : ∀ i j, i≠j → ∀ v : Plane, T j ≠ (fun p => p+v) '' T i) : ∃ M : ℤ, ∃ c : Fin n → PerfectGrid.Point, PerfectGrid.Dissection n M c ∧ 9≤n := by
  have each (i : Fin n) : ∃ t : Tile, (t.k=(side i:ℝ) ∨ t.k= -(side i:ℝ)) ∧ T i=t.region := by
    obtain ⟨p,q,r,hpos,hhor,h1,h2,h3,hT⟩ := hfaces i
    obtain ⟨t,he,hr⟩ := aligned_hull p q r _ (by exact_mod_cast hpos) hhor h1 h2 h3
    exact ⟨t,he,hT.trans hr⟩
  choose t hs he using each
  have hk (i : Fin n) : ∃ k : ℤ, (t i).k=k := by
    rcases hs i with h|h
    · exact ⟨(side i:ℤ),by simpa using h⟩
    · exact ⟨-(side i:ℤ),by simpa using h⟩
  have hnz (i : Fin n) : (t i).k≠0 := by
    obtain ⟨_,_,_,hpos,_⟩ := hfaces i
    have h : (0:ℝ)<side i := by exact_mod_cast hpos
    rcases hs i with eq|eq <;> linarith
  have outerHull : (outer L).region = convexHull ℝ {(0,0),(L,0),(0,L)} := by
    simpa [A,B,C,outer] using hull_of_region (outer L) hL.ne'
  exact aligned_grid hn hL t hk hnz (by simpa only [←he,outerHull] using hcov)
    (by simpa only [←he] using hd) (by simpa only [←he] using hp)
end
end LatticeMoments
namespace EquilateralChart
open OMA.S_oeis_a290653 Set
open EquilateralDissection (embed)
noncomputable section
open Classical
theorem grid_of_alignment (align : HorizontalAlignment) {n : ℕ} (hn : 2≤n)
    (h : HasPerfectDissection n) : ∃ M : ℤ, ∃ c : Fin n → PerfectGrid.Point, PerfectGrid.Dissection n M c ∧ 9≤n := by
  obtain ⟨L,S,side,T,⟨hL,p,q,r,hpq,hqr,hrp,hS⟩,hf,hcov,hd,hp⟩ := h
  obtain ⟨F,hF,hFp,hFq,hFr⟩ := normalize p q r L hL hpq hqr hrp
  let HF : Plane ≃ₜ Plane := (IsometryEquiv.mk F.toEquiv hF).toHomeomorph
  let U := fun i => F '' T i
  have faces (i : Fin n) : IsEquilateralTriangle (side i) (U i) := by
    obtain ⟨hs,a,b,c,hab,hbc,hca,hu⟩ := hf i
    exact ⟨hs,F a,F b,F c,(hF.dist_eq _ _).trans hab,(hF.dist_eq _ _).trans hbc,
      (hF.dist_eq _ _).trans hca,by simp [U,hu,affHull]⟩
  have cov : (⋃ i, U i)=convexHull ℝ {0,embed (L,0),embed (0,L)} := by
    change (⋃ i, F '' T i)=_
    rw [←Set.image_iUnion,hcov,hS,affHull,hFp,hFq,hFr]
  have dis (i j : Fin n) (hij : i≠j) : Disjoint (interior (U i)) (interior (U j)) :=
    TriangleTransport.interiors HF (hd i j hij)
  have per (i j : Fin n) (hij : i≠j) : ∀ v : Plane, U j ≠ (fun z => z+v) '' U i :=
    TriangleTransport.perfect F (hp i j hij)
  let V := fun i => embed.symm '' U i
  have metric (a b : Plane) :
      LatticeMoments.normSq (embed.symm a) (embed.symm b) = dist a b^2 := by
    simpa [Q,LatticeMoments.normSq] using (embed_Q (embed.symm a) (embed.symm b)).symm
  have level (a b : Plane) (hh : a 1=b 1) : (embed.symm a).2=(embed.symm b).2 := by
    change 2*(a 1)/Real.sqrt 3=2*(b 1)/Real.sqrt 3
    rw [hh]
  apply LatticeMoments.grid_for_horizontal_hulls hn hL V side
  · intro i
    obtain ⟨hs,a,b,c,hab,hbc,hca,hu⟩ := faces i
    have hor := align hL side U faces cov dis i a b c hab hbc hca hu
    refine ⟨embed.symm a,embed.symm b,embed.symm c,by exact_mod_cast hs,?_,
      by rw [metric,hab],by rw [metric,hbc],by rw [metric,hca],?_⟩
    · exact hor.imp (level _ _) (Or.imp (level _ _) (level _ _))
    · dsimp only [V]
      rw [hu,obliqueHull]
  · change (⋃ i, embed.symm '' U i)=_
    rw [←Set.image_iUnion,cov,obliqueHull]
    simp
    rfl
  · intro i j hij
    exact TriangleTransport.interiors embed.symm.toHomeomorph (dis i j hij)
  · intro i j hij
    exact TriangleTransport.perfect embed.symm.toLinearEquiv.toAffineEquiv (per i j hij)

theorem canonical_grid {n : ℕ} (hn : 2≤n) (h : HasPerfectDissection n) :
    ∃ M : ℤ, ∃ c : Fin n → PerfectGrid.Point, PerfectGrid.Dissection n M c ∧ 9≤n :=
  grid_of_alignment EquilateralDirection.horizontalAlignment hn h
theorem canonical_nine {n : ℕ} (hn : 2≤n) (h : HasPerfectDissection n) : 9≤n := by
  obtain ⟨_,_,_,lower⟩ := canonical_grid hn h
  exact lower
end
end EquilateralChart

/-- A nontrivial perfect Euclidean dissection cannot have order two through eight. -/
theorem OMA.solution : OMA.R_oeis_a290653_R1.H1 := by
  intro n hn h8 h
  have lower := EquilateralChart.canonical_nine hn h
  omega
