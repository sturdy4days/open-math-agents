import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Many triples in a four-term-progression-free set

An explicit deterministic specialization of Fox and Pohoata's separated
translates and Mathlib's Behrend bound. The resulting interval examples
defeat every fixed inverse-density-power estimate on the global triple count.
See TripleDensity.md for the original paper and precise scope.
-/

namespace RothLayers
open Finset

/-- Adjacent gaps have a common midpoint precisely when this translation
parameter is the one chosen for the third block. -/
def label (L : ℕ) (p : ℕ × ℕ × ℕ) := p.1+p.2.2+2*L-2*p.2.1

def slice (B : Finset ℕ) (L t : ℕ) := (B ×ˢ (B ×ˢ B)).filter (fun p => label L p=t)

theorem choose_translation {B : Finset ℕ} {L : ℕ} (hs : B⊆range L) :
    ∃ t≤4*L, B.card^3 ≤ (4*L+1)*(slice B L t).card := by
  let C := B ×ˢ (B ×ˢ B)
  let R := range (4*L+1)
  have within : Set.MapsTo (label L) (C:Set _) (R:Set _) := by
    rintro ⟨x,y,z⟩ h
    obtain ⟨hx,hp⟩ := mem_product.mp h
    obtain ⟨hy,hz⟩ := mem_product.mp hp
    have X : x<L := mem_range.mp (hs hx)
    have Z : z<L := mem_range.mp (hs hz)
    apply mem_range.mpr
    simp only [label]
    omega
  have nonempty : R.Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨t,ht,big⟩ := exists_max_image R (fun i => (slice B L i).card) nonempty
  refine ⟨t,by have := mem_range.mp ht; omega,?_⟩
  have partition : C.card=∑ i∈R,(slice B L i).card := card_eq_sum_card_fiberwise within
  have total := sum_le_sum big
  rw [←partition,sum_const,smul_eq_mul] at total
  simpa [C,R,pow_succ,Nat.mul_assoc] using total

/-- Count strictly increasing three-term progressions once, in their natural order. -/
def progressions (A : Finset ℕ) :=
  (A ×ˢ (A ×ˢ A)).filter (fun p => p.1<p.2.1 ∧ p.2.1<p.2.2 ∧ p.1+p.2.2=p.2.1+p.2.1)

end RothLayers

namespace RothLayers
open Finset

def layers (L : ℕ) (f : ℕ → ℕ) (B : Finset ℕ) : Finset ℕ :=
  (range 3).biUnion fun i => B.image (fun x => (12*L+1)*i + f i + x)

/-- Unpack one retained point into its block index and original seed point. -/
theorem mem_layers {L : ℕ} {f : ℕ → ℕ} {B : Finset ℕ} {n : ℕ} :
    n ∈ layers L f B ↔ ∃ i < 3, ∃ x ∈ B, (12*L+1)*i + f i + x = n := by
  simp [layers]

/-- The low coordinate of every term is strictly smaller than `5*L`. -/
private lemma low {L : ℕ} {f : ℕ → ℕ} {B : Finset ℕ}
    (hB : B ⊆ range L) (hf : ∀ i < 3, f i ≤ 4*L) {i x : ℕ} (hi : i < 3) (hx : x ∈ B) :
    f i+x < 5*L := by
  have a := hf i hi
  have b := mem_range.mp (hB hx)
  omega

private lemma blocks_disjoint {L : ℕ} {f : ℕ → ℕ} {B : Finset ℕ}
    (hB : B ⊆ range L) (hf : ∀ i < 3, f i ≤ 4*L) {i j : ℕ}
    (hi : i < 3) (hj : j < 3) (ne : i≠j) :
    Disjoint (B.image (fun x => (12*L+1)*i+f i+x)) (B.image (fun x => (12*L+1)*j+f j+x)) := by
  refine disjoint_left.mpr ?_
  rintro n hn hn'
  obtain ⟨x,hx,ex⟩ := mem_image.mp hn
  obtain ⟨y,hy,ey⟩ := mem_image.mp hn'
  have eq := ex.trans ey.symm
  have lx := low hB hf hi hx
  have ly := low hB hf hj hy
  have high {i t : ℕ} (ht : t < 12*L+1) : ((12*L+1)*i+t)/(12*L+1)=i := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, Nat.add_zero]
  rw [Nat.add_assoc,Nat.add_assoc] at eq
  have same := congrArg (· / (12*L+1)) eq
  rw [high (by omega),high (by omega)] at same
  exact ne same

/-- The three images are pairwise disjoint, and translations preserve cardinality. -/
theorem layers_card {L : ℕ} {f : ℕ → ℕ} {B : Finset ℕ}
    (hB : B ⊆ range L) (hf : ∀ i < 3, f i ≤ 4*L) : (layers L f B).card=3*B.card := by
  unfold layers
  rw [card_biUnion (fun i hi j hj hne => blocks_disjoint hB hf (mem_range.mp hi) (mem_range.mp hj) hne)]
  simp [card_image_of_injective, show ∀ i : ℕ, Function.Injective (fun x : ℕ => (12*L+1)*i+f i+x) from
    fun _ _ _ h => Nat.add_left_cancel h]

/-- The final retained point is at most `29*L+1`. -/
theorem layers_subset_sharp {L : ℕ} {f : ℕ → ℕ} {B : Finset ℕ}
    (hB : B ⊆ range L) (hf : ∀ i < 3, f i ≤ 4*L) : layers L f B ⊆ range (29*L+2) := by
  intro n hn
  obtain ⟨i,hi,x,hx,rfl⟩ := mem_layers.mp hn
  have bound := Nat.mul_le_mul_left (12*L+1) (show i≤2 by omega)
  have small := low hB hf hi hx
  apply mem_range.mpr; omega

theorem layers_subset {L : ℕ} {f : ℕ → ℕ} {B : Finset ℕ}
    (hB : B ⊆ range L) (hf : ∀ i < 3, f i ≤ 4*L) : layers L f B ⊆ range (30*L+3) :=
  (layers_subset_sharp hB hf).trans (range_mono (by omega))

/-- There is no carry from a pair of low coordinates to their block index. -/
private lemma high_pair {L a b i j : ℕ} (ha : a < 5*L) (hb : b < 5*L) :
    ((12*L+1)*i+a+((12*L+1)*j+b))/(12*L+1)=i+j := by
  have e : (12*L+1)*i+a+((12*L+1)*j+b) = (12*L+1)*(i+j)+(a+b) := by
    rw [Nat.mul_add]; omega
  rw [e,Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega),Nat.add_zero]

/-- No nonconstant four-term arithmetic progression survives in the union. -/
theorem layers_no_four {L : ℕ} {f : ℕ → ℕ} {B : Finset ℕ}
    (hB : B ⊆ range L) (hf : ∀ i < 3, f i ≤ 4*L) (free : ThreeAPFree (B : Set ℕ)) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ j < 4, a+j*d ∈ layers L f B := by
  rintro ⟨a,d,hd,hit⟩
  obtain ⟨i₀,h₀,x₀,b₀,e₀⟩ := mem_layers.mp (hit 0 (by decide))
  obtain ⟨i₁,h₁,x₁,b₁,e₁⟩ := mem_layers.mp (hit 1 (by decide))
  obtain ⟨i₂,h₂,x₂,b₂,e₂⟩ := mem_layers.mp (hit 2 (by decide))
  obtain ⟨i₃,h₃,x₃,b₃,e₃⟩ := mem_layers.mp (hit 3 (by decide))
  rw [Nat.add_assoc] at e₀ e₁ e₂ e₃
  have eq₁ : i₀+i₂=i₁+i₁ := by
    have pair := high_pair (i:=i₀) (j:=i₂) (low hB hf h₀ b₀) (low hB hf h₂ b₂)
    have middle := high_pair (i:=i₁) (j:=i₁) (low hB hf h₁ b₁) (low hB hf h₁ b₁)
    rw [e₀,e₂] at pair; rw [e₁] at middle
    have e : a+0*d+(a+2*d)=a+1*d+(a+1*d) := by omega
    rw [e] at pair; exact pair.symm.trans middle
  have eq₂ : i₁+i₃=i₂+i₂ := by
    have pair := high_pair (i:=i₁) (j:=i₃) (low hB hf h₁ b₁) (low hB hf h₃ b₃)
    have middle := high_pair (i:=i₂) (j:=i₂) (low hB hf h₂ b₂) (low hB hf h₂ b₂)
    rw [e₁,e₃] at pair; rw [e₂] at middle
    have e : a+1*d+(a+3*d)=a+2*d+(a+2*d) := by omega
    rw [e] at pair; exact pair.symm.trans middle
  have same₁ : i₁=i₀ := by omega
  have same₂ : i₂=i₀ := by omega
  rw [same₁] at e₁
  rw [same₂] at e₂
  have coincide := free b₀ b₁ b₂ (show x₀+x₂=x₁+x₁ by omega)
  omega

end RothLayers

namespace RothLayers
open Finset

def offsets (L t i : ℕ) : ℕ := if i=2 then 4*L-t else 2*L

theorem slice_embeds {B : Finset ℕ} {L t : ℕ} (hs : B⊆range L) (ht : t≤4*L) :
    (slice B L t).card ≤ (progressions (layers L (offsets L t) B)).card := by
  let K := 12*L+1
  let g : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun p =>
    (2*L+p.1,K+2*L+p.2.1,2*K+(4*L-t)+p.2.2)
  have inj : Function.Injective g := by
    rintro ⟨x,y,z⟩ ⟨u,v,w⟩ h
    simp only [g,Prod.mk.injEq,Nat.add_right_inj] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  have sub : (slice B L t).image g ⊆ progressions (layers L (offsets L t) B) := by
    intro p hp
    obtain ⟨⟨x,y,z⟩,hm,rfl⟩ := mem_image.mp hp
    obtain ⟨inside,eq⟩ := mem_filter.mp hm
    obtain ⟨hx,hyz⟩ := mem_product.mp inside
    obtain ⟨hy,hz⟩ := mem_product.mp hyz
    have X : x<L := mem_range.mp (hs hx)
    have Y : y<L := mem_range.mp (hs hy)
    have Z : z<L := mem_range.mp (hs hz)
    change x+z+2*L-2*y=t at eq
    have mem (i b : ℕ) (hi : i<3) (hb : b∈B) :
        K*i+offsets L t i+b∈layers L (offsets L t) B :=
      mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_image.mpr ⟨b,hb,rfl⟩⟩
    have m0 := mem 0 x (by decide) hx
    have m1 := mem 1 y (by decide) hy
    have m2 := mem 2 z (by decide) hz
    simp [offsets,Nat.mul_comm K] at m0 m1 m2
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨m0,mem_product.mpr ⟨m1,m2⟩⟩,?_⟩
    dsimp only [g,K]
    omega
  exact (card_image_of_injective _ inj) ▸ card_le_card sub

/-- Every seed yields a four-free set with a cross-block triple count of
at least the cube of the seed size divided by 4L+1. -/
theorem from_seed {B : Finset ℕ} {L : ℕ} (hs : B⊆range L) (free : ThreeAPFree (B:Set ℕ)) :
    ∃ A : Finset ℕ, A⊆range (30*L+3) ∧ A.card=3*B.card ∧
      (¬∃ a d : ℕ, 0<d ∧ ∀ j<4, a+j*d∈A) ∧
      B.card^3 ≤ (4*L+1)*(progressions A).card := by
  obtain ⟨t,ht,big⟩ := choose_translation hs
  have hf : ∀ i<3, offsets L t i≤4*L := by intro i _; unfold offsets; split <;> omega
  exact ⟨_,layers_subset hs hf,layers_card hs hf,layers_no_four hs hf free,
    big.trans (Nat.mul_le_mul_left _ (slice_embeds hs ht))⟩

theorem finite_construction (L : ℕ) :
    ∃ A : Finset ℕ, A⊆range (30*L+3) ∧ A.card=3*rothNumberNat L ∧
      (¬∃ a d : ℕ, 0<d ∧ ∀ j<4, a+j*d∈A) ∧
      (rothNumberNat L)^3 ≤ (4*L+1)*(progressions A).card := by
  obtain ⟨B,hs,card,free⟩ := rothNumberNat_spec L
  simpa only [←card] using from_seed hs free

end RothLayers

namespace TripleDensity
open Filter Real
open scoped Topology

/-- Behrend's explicit L exp(-4 sqrt(log L)) bound absorbs every positive
loss in the exponent. -/
theorem roth_power_lower (δ : ℝ) (hδ : 0<δ) :
    ∀ᶠ L : ℕ in atTop, (L:ℝ)^(1-δ) ≤ rothNumberNat L := by
  have far : Tendsto (fun L : ℕ => Real.sqrt (Real.log (L:ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [far.eventually_ge_atTop (4/δ), eventually_ge_atTop 1] with L cut pos
  have one : (1:ℝ) ≤ L := by exact_mod_cast pos
  have lp : 0 < (L:ℝ) := by linarith
  have logpos := Real.log_nonneg one
  have diff : 0 ≤ δ * Real.sqrt (Real.log L) - 4 := by
    have bound := (div_le_iff₀ hδ).mp cut
    linarith
  have scale := mul_nonneg (Real.sqrt_nonneg (Real.log L)) diff
  calc
    (L:ℝ)^(1-δ) = Real.exp (Real.log L * (1-δ)) := Real.rpow_def_of_pos lp _
    _ ≤ Real.exp (Real.log L + -(4 * Real.sqrt (Real.log L))) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.sq_sqrt logpos]
    _ = (L:ℝ)*Real.exp (-4*Real.sqrt (Real.log L)) := by
      rw [Real.exp_add,Real.exp_log lp,neg_mul]
    _ ≤ rothNumberNat L := Behrend.roth_lower_bound

/-- A lower power of L, even with a fixed multiplier, is eventually beaten
by the requested higher power of the actual Roth number. -/
theorem polynomial_amplification (C p q : ℝ) (pq : p<q) (hq : 0<q) :
    ∀ᶠ L : ℕ in atTop, C*(L:ℝ)^p < (rothNumberNat L:ℝ)^q := by
  let d := (q-p)/2
  have dp : 0<d := by dsimp [d]; linarith
  have grow : Tendsto (fun L : ℕ => (L:ℝ)^d) atTop atTop :=
    (tendsto_rpow_atTop dp).comp tendsto_natCast_atTop_atTop
  filter_upwards [grow.eventually_gt_atTop C,roth_power_lower (d/q) (div_pos dp hq),
    eventually_ge_atTop 1] with L high small pos
  have lp : 0<(L:ℝ) := by exact_mod_cast (show 0<L by omega)
  have expo : (1-d/q)*q=p+d := by dsimp [d]; field_simp; ring
  calc
    C*(L:ℝ)^p < (L:ℝ)^d * (L:ℝ)^p := mul_lt_mul_of_pos_right high (Real.rpow_pos_of_pos lp _)
    _ = (L:ℝ)^(p+d) := by rw [Real.rpow_add lp]; ring
    _ = ((L:ℝ)^(1-d/q))^q := by rw [←Real.rpow_mul lp.le,expo]
    _ ≤ (rothNumberNat L:ℝ)^q := Real.rpow_le_rpow (Real.rpow_nonneg lp.le _) small hq.le

/-- The single numerical inequality needed to rule out an incidence bound
C N (N/|A|)^β. The factors here are exactly those of the finite construction. -/
theorem incidence_amplification (β C : ℝ) (hb : 0≤β) (hc : 0<C) :
    ∀ᶠ L : ℕ in atTop, C*(4*(L:ℝ)+1)*(30*(L:ℝ)+3)^(β+1) <
      (rothNumberNat L:ℝ)^(β+3) := by
  have main := polynomial_amplification (5*C*(33:ℝ)^(β+1)) (β+2) (β+3) (by linarith) (by linarith)
  filter_upwards [main,eventually_ge_atTop 1] with L cert pos
  have one : (1:ℝ)≤L := by exact_mod_cast pos
  have lp : 0<(L:ℝ) := by linarith
  have den : 4*(L:ℝ)+1 ≤ 5*L := by linarith
  have size : 30*(L:ℝ)+3 ≤ 33*L := by linarith
  calc
    C*(4*(L:ℝ)+1)*(30*(L:ℝ)+3)^(β+1)
        ≤ C*(5*(L:ℝ))*(33*(L:ℝ))^(β+1) := by gcongr
    _ = (5*C*(33:ℝ)^(β+1))*(L:ℝ)^(β+2) := by
      have split : (L:ℝ)^(β+2) = (L:ℝ)^(β+1)*(L:ℝ) := by
        rw [show β+2=(β+1)+1 by ring,Real.rpow_add lp (β+1) 1,Real.rpow_one]
      rw [split,Real.mul_rpow (by norm_num) lp.le]
      ring
    _ < _ := cert

/-- Transfer the numerical obstruction to the size k and triple count t of
any instance meeting the finite construction's inequalities. -/
theorem two_counts_obstruct {L k t : ℕ} {β C : ℝ} (hb : 0≤β) (_hc : 0<C)
    (_hL : 1≤L) (hk : rothNumberNat L≤k) (ht : (rothNumberNat L)^3 ≤ (4*L+1)*t)
    (hr : 0<rothNumberNat L)
    (cert : C*(4*(L:ℝ)+1)*(30*(L:ℝ)+3)^(β+1)<(rothNumberNat L:ℝ)^(β+3)) :
    C*(30*(L:ℝ)+3)*(((30*(L:ℝ)+3)/(k:ℝ))^β)<t := by
  let n : ℝ := 30*(L:ℝ)+3
  let w : ℝ := 4*(L:ℝ)+1
  have np : 0<n := by dsimp [n]; positivity
  have wp : 0<w := by dsimp [w]; positivity
  have rp : 0<(rothNumberNat L:ℝ) := by exact_mod_cast hr
  have rk : (rothNumberNat L:ℝ)≤k := by exact_mod_cast hk
  have kp := rp.trans_le rk
  have top : (rothNumberNat L:ℝ)^3 ≤ w*t := by dsimp [w]; exact_mod_cast ht
  change C*w*n^(β+1)<_ at cert
  change C*n*(n/k)^β<t
  have split : (rothNumberNat L:ℝ)^(β+3) =
      (rothNumberNat L:ℝ)^β*(rothNumberNat L:ℝ)^(3:ℕ) := by
    rw [Real.rpow_add rp]; norm_num
  rw [split] at cert
  have high : C*w*n^(β+1)<(k:ℝ)^β*(w*t) := cert.trans_le
    (mul_le_mul (Real.rpow_le_rpow rp.le rk hb) top (by positivity) (by positivity))
  rw [Real.rpow_add np β 1,Real.rpow_one] at high
  rw [Real.div_rpow np.le kp.le,←mul_div_assoc,div_lt_iff₀ (Real.rpow_pos_of_pos kp β)]
  apply lt_of_mul_lt_mul_left (a:=w) _ wp.le
  linarith only [show w * (C*n*n^β) < w * ((t:ℝ)*(k:ℝ)^β) by nlinarith only [high]]

/-- The same seed simultaneously supplies almost-linearly many points and
almost-quadratically many triples in its ambient interval. -/
theorem near_full_counts (ε : ℝ) (he : 0<ε) :
    ∀ᶠ L : ℕ in atTop,
      (30*(L:ℝ)+3)^(1-ε) < (rothNumberNat L:ℝ) ∧
      (4*(L:ℝ)+1)*(30*(L:ℝ)+3)^(2-ε) < (rothNumberNat L:ℝ)^(3:ℕ) := by
  let δ : ℝ := min ε (1/2)
  have dp : 0<δ := lt_min he (by norm_num)
  have de : δ≤ε := min_le_left _ _
  have cap : δ≤1/2 := min_le_right _ _
  have low := polynomial_amplification ((33:ℝ)^(1-δ)) (1-δ) 1 (by linarith) (by norm_num)
  have high := polynomial_amplification (5*(33:ℝ)^(2-δ)) (3-δ) 3 (by linarith) (by norm_num)
  filter_upwards [low,high,eventually_ge_atTop 1] with L p q pos
  let n : ℝ := 30*(L:ℝ)+3
  have one : (1:ℝ)≤L := by exact_mod_cast pos
  have lp : 0<(L:ℝ) := by linarith
  have n1 : 1≤n := by dsimp [n]; linarith
  have sz : n≤33*L := by dsimp [n]; linarith
  have width : 4*(L:ℝ)+1 ≤ 5*L := by linarith
  have compare (i : ℝ) (nn : 0 ≤ i-δ) :
      n^(i-ε) ≤ (33:ℝ)^(i-δ)*(L:ℝ)^(i-δ) := by
    rw [← Real.mul_rpow (by norm_num : 0≤(33:ℝ)) lp.le]
    exact (Real.rpow_le_rpow_of_exponent_le n1 (by linarith : i-ε ≤ i-δ)).trans
      (Real.rpow_le_rpow (by linarith) sz nn)
  constructor
  · change n^(1-ε)<_
    rw [Real.rpow_one] at p
    exact (compare 1 (by linarith)).trans_lt p
  · change (4*(L:ℝ)+1)*n^(2-ε)<_
    calc
      _ ≤ (5*(L:ℝ))*((33:ℝ)^(2-δ)*(L:ℝ)^(2-δ)) :=
        mul_le_mul width (compare 2 (by linarith)) (Real.rpow_nonneg (by linarith) _) (by positivity)
      _ = (5*(33:ℝ)^(2-δ))*(L:ℝ)^(3-δ) := by
        have e : (L:ℝ)^(3-δ)=(L:ℝ)^(2-δ)*(L:ℝ) := by
          rw [show 3-δ=(2-δ)+1 by ring,Real.rpow_add lp (2-δ) 1,Real.rpow_one]
        rw [e]; ring
      _ < _ := by exact_mod_cast q

/-- The explicit three-layer seed has size comparable to the actual ambient
Roth number: at most 31 adjacent intervals of length L cover the range. -/
theorem compare_seed_to_ambient {L k : ℕ} (hL : 3≤L) (hk : k=3*rothNumberNat L) :
    3*rothNumberNat (30*L+3) ≤ 31*k ∧ k ≤ 3*rothNumberNat (30*L+3) := by
  have split : ∀ m : ℕ, rothNumberNat (m*L) ≤ m*rothNumberNat L := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul,Nat.succ_mul]
      exact (rothNumberNat_add_le _ _).trans (Nat.add_le_add_right ih _)
  have upper := (rothNumberNat.mono (show 30*L+3 ≤ 31*L by omega)).trans (split 31)
  have lower := rothNumberNat.mono (show L ≤ 30*L+3 by omega)
  omega

end TripleDensity

namespace RothLayers
open Finset Filter

/-- Every fixed inverse-density power fails as a global upper bound for
the number of three-term progressions in four-progression-free sets. -/
theorem density_obstruction (β C : ℝ) (hb : 0≤β) (hc : 0<C) :
    ∀ᶠ L : ℕ in atTop, ∃ A : Finset ℕ,
      A⊆range (30*L+3) ∧ A.card=3*rothNumberNat L ∧
      (¬∃ a d : ℕ, 0<d ∧ ∀ j<4, a+j*d∈A) ∧
      C*(30*(L:ℝ)+3)*(((30*(L:ℝ)+3)/(A.card:ℝ))^β) < (progressions A).card := by
  filter_upwards [TripleDensity.incidence_amplification β C hb hc,
    TripleDensity.roth_power_lower 1 (by norm_num),eventually_ge_atTop 1] with L cert positive hL
  obtain ⟨A,inside,card,free,many⟩ := finite_construction L
  refine ⟨A,inside,card,free,TripleDensity.two_counts_obstruct hb hc hL (by omega) many ?_ cert⟩
  norm_num at positive
  exact_mod_cast positive

/-- For every positive loss, the same four-free examples simultaneously
have almost full cardinality exponent and almost quadratic triple count. -/
theorem nearly_quadratic (ε : ℝ) (he : 0<ε) :
    ∀ᶠ L : ℕ in atTop, ∃ A : Finset ℕ,
      A⊆range (30*L+3) ∧ (¬∃ a d : ℕ, 0<d ∧ ∀ j<4, a+j*d∈A) ∧
      3*rothNumberNat (30*L+3)≤31*A.card ∧ A.card≤3*rothNumberNat (30*L+3) ∧
      (30*(L:ℝ)+3)^(1-ε)<A.card ∧ (30*(L:ℝ)+3)^(2-ε)<(progressions A).card := by
  filter_upwards [TripleDensity.near_full_counts ε he,eventually_ge_atTop 3] with L gain hL
  obtain ⟨A,inside,card,free,many⟩ := finite_construction L
  obtain ⟨lo,hi⟩ := TripleDensity.compare_seed_to_ambient hL card
  refine ⟨A,inside,free,lo,hi,gain.1.trans_le (by exact_mod_cast (show rothNumberNat L≤A.card by omega)),?_⟩
  have bound : (rothNumberNat L:ℝ)^(3:ℕ) ≤ (4*(L:ℝ)+1)*((progressions A).card:ℝ) := by exact_mod_cast many
  exact (mul_lt_mul_iff_right₀ (by positivity : 0<4*(L:ℝ)+1)).mp (gain.2.trans_le bound)

end RothLayers
