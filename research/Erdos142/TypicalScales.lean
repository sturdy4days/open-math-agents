import FormalConjectures.ErdosProblems.«142»
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Tactic

/-!
# Typical geometric scales of the Roth number and its extremizers

The interval bridge below is wonsukchoi's desk contribution #175343. The subsequent
lemmas combine interval subadditivity with Mathlib's quantitative Behrend bound.
See the companion note `TypicalScales.md` for the finite estimates and their interpretation.
-/
open Finset

namespace OMA.Bridge142

lemma isAPOfLength_triple {a b c : ℕ} (hlt : a < b) (habc : a + c = b + b) :
    ({a, b, c} : Set ℕ).IsAPOfLength 3 := by
  refine ⟨a, b - a, ?_, ?_⟩
  · have h1 : ({a, b, c} : Set ℕ) = ((({a, b, c} : Finset ℕ)) : Set ℕ) := by simp
    rw [h1, ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard]
    have h2 : ({a, b, c} : Finset ℕ).card = 3 := by
      rw [Finset.card_eq_three]
      exact ⟨a, b, c, by omega, by omega, by omega, rfl⟩
    rw [h2]; rfl
  · ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, smul_eq_mul,
      exists_prop]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by norm_num, by omega⟩
      · exact ⟨1, by norm_num, by omega⟩
      · exact ⟨2, by norm_num, by omega⟩
    · rintro ⟨n, hn, rfl⟩
      have hn' : n < 3 := by exact_mod_cast hn
      interval_cases n
      · left; omega
      · right; left; omega
      · right; right; omega

/-- Upstream progression-freeness of length three is Mathlib's `ThreeAPFree` on naturals. -/
theorem isAPOfLengthFree_three_iff (s : Set ℕ) :
    s.IsAPOfLengthFree 3 ↔ ThreeAPFree s := by
  constructor
  · intro h a ha b hb c hc habc
    by_contra hne
    have key : ∀ x y z : ℕ, x ∈ s → y ∈ s → z ∈ s → x < y → x + z = y + y → False := by
      intro x y z hx hy hz hlt hxyz
      have hsub : ({x, y, z} : Set ℕ) ⊆ s := by
        intro w hw
        rcases hw with rfl | rfl | rfl <;> assumption
      have h3 := h _ hsub (isAPOfLength_triple hlt hxyz)
      norm_num at h3
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact key a b c ha hb hc hlt habc
    · exact key c b a hc hb ha (by omega) (by omega)
  · intro h t hts ⟨a, d, hcard, heq⟩
    exfalso
    have mem : ∀ n : ℕ, n < 3 → a + n * d ∈ t := by
      intro n hn
      rw [heq]
      exact ⟨n, by exact_mod_cast hn, by simp⟩
    have h0 := hts (mem 0 (by norm_num))
    have h1 := hts (mem 1 (by norm_num))
    have h2 := hts (mem 2 (by norm_num))
    have hd : a + 0 * d = a + 1 * d := h h0 h1 h2 (by ring)
    have hd0 : d = 0 := by omega
    subst hd0
    have ht : t = {a} := by
      rw [heq]; ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, smul_zero, add_zero, exists_prop]
      exact ⟨fun ⟨_, _, hx⟩ => hx.symm, fun hx => ⟨0, by norm_num, hx.symm⟩⟩
    rw [ht] at hcard
    simp at hcard

/-- The upstream extremal function for length three is Mathlib's Roth number. -/
theorem maxCard_three_eq_rothNumberNat (N : ℕ) :
    Set.IsAPOfLengthFree.maxCard 3 N = rothNumberNat N := by
  have hI : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hR : rothNumberNat N = addRothNumber (Finset.Icc 1 N) := by
    rw [hI, addRothNumber_Ico]; simp
  rw [hR]
  unfold Set.IsAPOfLengthFree.maxCard
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨t, hts, hcard, hfree⟩ := addRothNumber_spec (Finset.Icc 1 N)
    exact ⟨t, hts, (isAPOfLengthFree_three_iff _).2 hfree, hcard⟩
  · rintro n ⟨S, hS, hfree, rfl⟩
    exact ((isAPOfLengthFree_three_iff _).1 hfree).le_addRothNumber hS

end OMA.Bridge142

namespace RothScales
open Finset Real

theorem mul_bound (a n : ℕ) : rothNumberNat (a*n) ≤ a*rothNumberNat n := by
  induction a with
  | zero => simp [rothNumberNat_zero]
  | succ a ih =>
    simpa only [Nat.succ_mul] using (rothNumberNat_add_le (a*n) n).trans (Nat.add_le_add_right ih _)

theorem rpos {N : ℕ} (hn : 0<N) : (0:ℝ)<rothNumberNat N :=
  (mul_pos (by exact_mod_cast hn) (Real.exp_pos _)).trans_le Behrend.roth_lower_bound

/-- Cumulative logarithmic density loss. -/
noncomputable def deficiency (q j : ℕ) : ℝ := j*Real.log q - Real.log (rothNumberNat (q^j))

private theorem def_nonneg {q : ℕ} (hq : 2≤q) (j : ℕ) : 0≤deficiency q j := by
  have pos := rpos (N:=q^j) (pow_pos (by omega) _)
  have cap : (rothNumberNat (q^j):ℝ) ≤ (q:ℝ)^j := by exact_mod_cast rothNumberNat_le (q^j)
  have l := Real.log_le_log pos cap
  rw [Real.log_pow] at l
  exact sub_nonneg.2 l

private theorem def_bound {q : ℕ} (hq : 2≤q) (j : ℕ) :
    deficiency q j ≤ 4*Real.sqrt ((j:ℝ)*Real.log q) := by
  have qpos : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have h : (q:ℝ)^j * Real.exp (-4*Real.sqrt (Real.log ((q:ℝ)^j))) ≤ rothNumberNat (q^j) := by
    simpa only [Nat.cast_pow] using (Behrend.roth_lower_bound (N:=q^j))
  have l := Real.log_le_log (mul_pos (pow_pos qpos j) (Real.exp_pos _)) h
  rw [Real.log_mul (pow_ne_zero _ qpos.ne') (Real.exp_pos _).ne',Real.log_exp,Real.log_pow] at l
  unfold deficiency; linarith

/-- Relative shortfall in filling q^h copies of an optimal q^j-point interval problem. -/
noncomputable def loss (q j h : ℕ) : ℝ :=
  1 - (rothNumberNat (q^(j+h)):ℝ) / ((q:ℝ)^h * rothNumberNat (q^j))

private theorem loss_nonneg {q : ℕ} (hq : 2 ≤ q) (j h : ℕ) : 0 ≤ loss q j h := by
  have hp : 0 < q := by omega
  have den := mul_pos (pow_pos (by exact_mod_cast hp : 0<(q:ℝ)) h) (rpos (pow_pos hp j))
  apply sub_nonneg.mpr
  rw [div_le_one den]
  exact_mod_cast (show rothNumberNat (q^(j+h)) ≤ q^h * rothNumberNat (q^j) by
    rw [Nat.add_comm j h,pow_add]; apply mul_bound)

private theorem loss_le {q : ℕ} (hq : 2 ≤ q) (j h : ℕ) :
    loss q j h ≤ deficiency q (j+h) - deficiency q j := by
  have hp : 0 < q := by omega
  have qp : 0<(q:ℝ) := by exact_mod_cast hp
  have den := mul_pos (pow_pos qp h) (rpos (pow_pos hp j))
  have top := rpos (pow_pos hp (j+h))
  have l := Real.log_le_sub_one_of_pos (div_pos top den)
  rw [Real.log_div top.ne' den.ne', Real.log_mul (pow_ne_zero _ qp.ne') (rpos (pow_pos hp j)).ne',Real.log_pow] at l
  unfold loss deficiency
  push_cast; linarith

/-- Sum of all relative filling shortfalls, over m consecutive starting exponents. -/
theorem total_loss {q : ℕ} (hq : 2≤q) (h m : ℕ) :
    ∑ j ∈ range m, loss q j h ≤ 4 * h * Real.sqrt (((m+h:ℕ):ℝ)*Real.log q) := by
  let d := deficiency q
  have s1 := sum_range_add d h m
  have s2 := sum_range_add d m h
  rw [Nat.add_comm h m] at s1
  have bound (i : ℕ) (hi : i∈range h) : d (m+i) ≤ 4*Real.sqrt (((m+h:ℕ):ℝ)*Real.log q) := by
    apply (def_bound hq (m+i)).trans
    have hl : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤q by omega))
    have le : ((m+i:ℕ):ℝ) ≤ ((m+h:ℕ):ℝ) := by exact_mod_cast (Nat.add_le_add_left (Nat.le_of_lt (mem_range.1 hi)) m)
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right le hl)) (by norm_num)
  have s0 : 0≤∑ i ∈ range h, d i := sum_nonneg (fun i _ => def_nonneg hq i)
  calc
    _ ≤ ∑ j ∈ range m, (d (j+h)-d j) := sum_le_sum (fun j _ => loss_le hq j h)
    _ = (∑ j ∈ range h, d (m+j)) - ∑ j ∈ range h, d j := by
      simp only [sum_sub_distrib]
      simp_rw [Nat.add_comm _ h]
      linarith
    _ ≤ ∑ j ∈ range h, (4*Real.sqrt (((m+h:ℕ):ℝ)*Real.log q)) := by
      apply (sub_le_self _ s0).trans
      exact sum_le_sum bound
    _ = _ := by simp; ring

/-- A finite exceptional-scale estimate, valid even for depths depending on m. -/
theorem exceptional_scales {q : ℕ} (hq : 2≤q) (h m : ℕ) (δ : ℝ) :
    δ * ((range m).filter (fun j => δ ≤ loss q j h)).card ≤
      4 * h * Real.sqrt (((m+h:ℕ):ℝ)*Real.log q) := by
  classical
  let B := (range m).filter (fun j => δ ≤ loss q j h)
  calc
    _ = ∑ _j ∈ B, δ := by simp [B,mul_comm]
    _ ≤ ∑ j ∈ B, loss q j h := sum_le_sum (fun j hj => (mem_filter.1 hj).2)
    _ ≤ ∑ j ∈ range m, loss q j h := sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      (fun i _ _ => loss_nonneg hq i h)
    _ ≤ _ := total_loss hq h m
end RothScales

namespace RothScales
open Finset Real

/-- A positive-step arithmetic window with L sites. -/
def window (a d L : ℕ) : Finset ℕ := (range L).image (fun t => a+t*d)

private theorem window_cap {A : Finset ℕ} (free : ThreeAPFree (A : Set ℕ))
    (a : ℕ) {d : ℕ} (pos : 0<d) (L : ℕ) : (A ∩ window a d L).card ≤ rothNumberNat L := by
  let T := (range L).filter (fun t => a+t*d ∈ A)
  have inj : Function.Injective (fun t : ℕ => a+t*d) := by
    intro i j eq; exact Nat.eq_of_mul_eq_mul_right pos (Nat.add_left_cancel eq)
  have image : T.image (fun t => a+t*d) = A ∩ window a d L := by
    ext x
    constructor
    · intro hx
      obtain ⟨t,ht,rfl⟩ := mem_image.1 hx
      exact mem_inter.2 ⟨(mem_filter.1 ht).2,mem_image.2 ⟨t,(mem_filter.1 ht).1,rfl⟩⟩
    · intro hx
      obtain ⟨ha,hw⟩ := mem_inter.1 hx
      obtain ⟨t,ht,rfl⟩ := mem_image.1 hw
      exact mem_image.2 ⟨t,mem_filter.2 ⟨ht,ha⟩,rfl⟩
  rw [← image,card_image_of_injective _ inj]
  apply ThreeAPFree.le_rothNumberNat T _ (fun _ ht => mem_range.1 (mem_filter.1 ht).1) rfl
  intro u hu v hv w hw eq
  apply inj
  apply free (mem_filter.1 hu).2 (mem_filter.1 hv).2 (mem_filter.1 hw).2
  linear_combination d*eq

/-- An arbitrary partition into equally long positive-step progressions. -/
structure APPartition (N L B : ℕ) where
  start : Fin B → ℕ
  stride : Fin B → ℕ
  positive : ∀ i, 0 < stride i
  covers : univ.biUnion (fun i => window (start i) (stride i) L) = range N
  disjoint : ∀ i l, i ≠ l → Disjoint (window (start i) (stride i) L) (window (start l) (stride l) L)

def APPartition.count {N L B : ℕ} (P : APPartition N L B) (A : Finset ℕ) (i : Fin B) : ℕ :=
  (A ∩ window (P.start i) (P.stride i) L).card

private theorem counts_sum {N L B : ℕ} (P : APPartition N L B) {A : Finset ℕ} (hA : A ⊆ range N) :
    ∑ i, P.count A i = A.card := by
  let cells (i : Fin B) := A ∩ window (P.start i) (P.stride i) L
  have dis : (↑(univ : Finset (Fin B)) : Set (Fin B)).PairwiseDisjoint cells := by
    intro i _ l _ il
    exact (P.disjoint i l il).mono inter_subset_right inter_subset_right
  have cover : univ.biUnion cells = A := by
    ext x
    constructor
    · intro hx; obtain ⟨i,_,hi⟩ := mem_biUnion.1 hx; exact (mem_inter.1 hi).1
    · intro hx
      have hxN := hA hx
      rw [← P.covers] at hxN
      obtain ⟨i,hi,hwindow⟩ := mem_biUnion.1 hxN
      exact mem_biUnion.2 ⟨i,hi,mem_inter.2 ⟨hx,hwindow⟩⟩
  exact (card_biUnion dis).symm.trans (congrArg Finset.card cover)

noncomputable def underfilled {q j h : ℕ} (A : Finset ℕ)
    (P : APPartition (q^(j+h)) (q^j) (q^h)) (δ : ℝ) : Finset (Fin (q^h)) :=
  univ.filter (fun i => (P.count A i:ℝ) ≤ (1-δ)*rothNumberNat (q^j))

/-- Exact extremizers have an upper bound on their fraction of underfilled cells,
uniformly in the choice of partition. -/
theorem underfilled_budget {q j h : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A⊆range (q^(j+h))) (free : ThreeAPFree (A:Set ℕ)) (opt : A.card=rothNumberNat (q^(j+h)))
    (P : APPartition (q^(j+h)) (q^j) (q^h)) (δ : ℝ) :
    δ*(underfilled A P δ).card ≤ (q:ℝ)^h * loss q j h := by
  classical
  let r : ℝ := rothNumberNat (q^j)
  have rp : 0<r := rpos (pow_pos (by omega) j)
  have cap (i : Fin (q^h)) : (P.count A i : ℝ) ≤ r := by
    unfold APPartition.count; dsimp [r]
    exact_mod_cast window_cap free (P.start i) (P.positive i) (q^j)
  have allsum : ∑ i, (P.count A i : ℝ) = rothNumberNat (q^(j+h)) := by exact_mod_cast (counts_sum P hA).trans opt
  have deficit : (δ*r)*(underfilled A P δ).card ≤ (q:ℝ)^h*r - rothNumberNat (q^(j+h)) := by
    calc
      _ = ∑ _i ∈ underfilled A P δ, δ*r := by simp [mul_comm]
      _ ≤ ∑ i ∈ underfilled A P δ, (r-P.count A i) := by
        apply sum_le_sum
        intro i hi
        have ax : (P.count A i:ℝ) ≤ (1-δ)*r := (mem_filter.1 hi).2
        linarith
      _ ≤ ∑ i, (r-P.count A i) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sub_nonneg.2 (cap i))
      _ = _ := by rw [sum_sub_distrib,allsum]; simp
  have qp : 0 < (q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have id : (q:ℝ)^h * loss q j h * r = (q:ℝ)^h*r - rothNumberNat (q^(j+h)) := by
    unfold loss
    change _ * (1-_ / (_ * r)) * r = _
    field_simp [rp.ne',qp.ne']
  apply (le_of_mul_le_mul_right (a:=r))
  · rw [id]; linarith only [deficit]
  · exact rp

/-- A bad scale admits at least one extremizer and one partition with a fraction η of
cells all deficient by a relative amount δ. Its complement controls *every* such choice. -/
def BadPartitionScale (q j h : ℕ) (δ η : ℝ) : Prop :=
  ∃ A : Finset ℕ, A⊆range (q^(j+h)) ∧ ThreeAPFree (A:Set ℕ) ∧ A.card=rothNumberNat (q^(j+h)) ∧
  ∃ P : APPartition (q^(j+h)) (q^j) (q^h), η*(q:ℝ)^h ≤ (underfilled A P δ).card

open Classical in
noncomputable def badPartitionScales (q h m : ℕ) (δ η : ℝ) : Finset ℕ :=
  (range m).filter (fun j => BadPartitionScale q j h δ η)

/-- All but O(h sqrt(m+h)/(δη)) exponents control every optimal set and AP partition. -/
theorem partition_exceptions {q : ℕ} (hq : 2≤q) (h m : ℕ) {δ η : ℝ} (hδ : 0≤δ) (hη : 0≤η) :
    δ*η*(badPartitionScales q h m δ η).card ≤ 4*h*Real.sqrt (((m+h:ℕ):ℝ)*Real.log q) := by
  classical
  apply le_trans _ (exceptional_scales hq h m (δ*η))
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hδ hη)
  exact_mod_cast (card_le_card (show badPartitionScales q h m δ η ⊆ _ by
    intro j hj
    obtain ⟨inrange,A,hA,hf,opt,P,many⟩ := mem_filter.1 hj
    refine mem_filter.2 ⟨inrange,?_⟩
    have budget := underfilled_budget hq hA hf opt P δ
    have key := (mul_le_mul_of_nonneg_left many hδ).trans budget
    have qp : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
    exact (le_of_mul_le_mul_right (a:=(q:ℝ)^h)) (by linarith only [key]) (pow_pos qp _)))

end RothScales

namespace RothScales
open Finset Real

private theorem short_cap (n : ℕ) {L : ℕ} (hL : 0<L) :
    (rothNumberNat n:ℝ) ≤ ((n:ℝ)/L+1)*rothNumberNat L := by
  have below : n ≤ (n/L+1)*L := by
    have h := Nat.mod_add_div n L
    have b := Nat.mod_lt n hL
    rw [Nat.add_mul,one_mul]; rw [mul_comm (n/L)]
    omega
  have cap := (rothNumberNat.mono below).trans (mul_bound (n/L+1) L)
  have flo : ((n/L:ℕ):ℝ) ≤ (n:ℝ)/L := by
    apply (le_div_iff₀ (by exact_mod_cast hL)).2
    exact_mod_cast Nat.div_mul_le_self n L
  calc
    _ ≤ ((n/L:ℕ)+1:ℝ)*rothNumberNat L := by exact_mod_cast cap
    _ ≤ _ := by gcongr

private theorem profile_arithmetic {S B r x u : ℝ} (spos : 0<S) (bpos : 0<B) (rpos : 0<r)
    (hu : 0≤u) (hu1 : u≤1) (full : S ≤ B*r)
    (top : x ≤ (u*B+1)*r) (bottom : S-x ≤ ((1-u)*B+1)*r) :
    |x/S-u| ≤ ((1-S/(B*r))+1/B)/(1-(1-S/(B*r))) := by
  have epos := sub_nonneg.2 full
  have a := mul_nonneg hu epos
  have b := mul_nonneg (sub_nonneg.2 hu1) epos
  have test : |x-u*S| ≤ r+B*r-S := by rw [abs_le]; constructor <;> nlinarith
  have eq : ((1-S/(B*r))+1/B)/(1-(1-S/(B*r))) = (r+B*r-S)/S := by
    have : S/(B*r)≠0 := div_ne_zero spos.ne' (mul_ne_zero bpos.ne' rpos.ne')
    rw [sub_sub_cancel]; field_simp; ring
  rw [eq,show x/S-u=(x-u*S)/S by field_simp,abs_div,abs_of_pos spos]
  exact div_le_div_of_nonneg_right test spos.le

/-- Covers both the prefix of an exact maximizer and the finite extremal function itself. -/
theorem profile_bound {q j h n : ℕ} (hq : 2≤q) (hn : n≤q^(j+h)) {x : ℝ}
    (top : x ≤ rothNumberNat n) (rest : (rothNumberNat (q^(j+h)):ℝ)-x ≤ rothNumberNat (q^(j+h)-n)) :
    |x / rothNumberNat (q^(j+h)) - (n:ℝ)/(q:ℝ)^(j+h)| ≤
      (loss q j h + 1/(q:ℝ)^h)/(1-loss q j h) := by
  have qp : 0<q := by omega
  have qr : 0<(q:ℝ) := by exact_mod_cast qp
  have Np := pow_pos qr (j+h)
  have identity : (q:ℝ)^(j+h) = (q:ℝ)^j * (q:ℝ)^h := pow_add ..
  have nc : (n:ℝ) ≤ (q:ℝ)^(j+h) := by exact_mod_cast hn
  have div1 : (n:ℝ)/(q:ℝ)^(j+h)*(q:ℝ)^h = (n:ℝ)/(q:ℝ)^j := by rw [identity]; field_simp
  have div2 : (1-(n:ℝ)/(q:ℝ)^(j+h))*(q:ℝ)^h = ((q^(j+h)-n:ℕ):ℝ)/(q:ℝ)^j := by
    rw [Nat.cast_sub hn,Nat.cast_pow,identity]; field_simp
  unfold loss
  apply profile_arithmetic (r:=rothNumberNat (q^j)) (rpos (pow_pos qp _)) (pow_pos qr h)
    (rpos (pow_pos qp _)) (by positivity) ((div_le_one Np).2 nc)
  · exact_mod_cast (show rothNumberNat (q^(j+h)) ≤ q^h * rothNumberNat (q^j) by rw [Nat.add_comm j h,pow_add]; apply mul_bound)
  · rw [div1]; apply top.trans; simpa only [Nat.cast_pow] using short_cap n (pow_pos qp j)
  · rw [div2]; apply rest.trans; simpa only [Nat.cast_pow] using short_cap (q^(j+h)-n) (pow_pos qp j)

private theorem prefix_conditions {A : Finset ℕ} {N n : ℕ} (sub : A⊆range N)
    (free : ThreeAPFree (A:Set ℕ)) :
    (A ∩ range n).card ≤ rothNumberNat n ∧ A.card-(A ∩ range n).card ≤ rothNumberNat (N-n) := by
  have left : (A ∩ range n).card ≤ rothNumberNat n :=
    (free.mono (show (↑(A ∩ range n):Set ℕ)⊆A from fun _ hx => (mem_inter.1 hx).1)).le_addRothNumber inter_subset_right
  let T := A \ range n
  have incl : T ⊆ Ico n N := by
    intro x hx
    obtain ⟨hxA,hxn⟩ := mem_sdiff.1 hx
    exact mem_Ico.2 ⟨by simpa using hxn,mem_range.1 (sub hxA)⟩
  have right : T.card ≤ addRothNumber (Ico n N) :=
    (free.mono (show (T:Set ℕ) ⊆ A from fun _ hx => (mem_sdiff.1 hx).1)).le_addRothNumber incl
  rw [addRothNumber_Ico] at right
  exact ⟨left,by simpa [T,card_sdiff,Finset.inter_comm] using right⟩

/-- Some prefix or the prefix size of some extremizer deviates from the linear profile. -/
def BadProfile (q j h : ℕ) (ε : ℝ) : Prop :=
  ∃ n ≤ q^(j+h), (ε < |(rothNumberNat n:ℝ)/rothNumberNat (q^(j+h)) - (n:ℝ)/(q:ℝ)^(j+h)|) ∨
    ∃ A : Finset ℕ, A⊆range (q^(j+h)) ∧ ThreeAPFree (A:Set ℕ) ∧ A.card=rothNumberNat (q^(j+h)) ∧
      ε < |((A ∩ range n).card:ℝ)/rothNumberNat (q^(j+h)) - (n:ℝ)/(q:ℝ)^(j+h)|

open Classical in
noncomputable def badProfiles (q h m : ℕ) (ε : ℝ) : Finset ℕ :=
  (range m).filter (fun j => BadProfile q j h ε)

/-- Exceptional exponents for uniform linearity of all prefixes and all extremizers. -/
theorem profile_exceptions {q h : ℕ} (hq : 2 ≤ q) (m : ℕ) {ε : ℝ}
    (he : 0<ε) (he1 : ε≤1) (mesh : 1/(q:ℝ)^h ≤ ε/4) :
    (ε/4)*(badProfiles q h m ε).card ≤ 4*h*Real.sqrt (((m+h:ℕ):ℝ)*Real.log q) := by
  classical
  apply le_trans _ (exceptional_scales hq h m (ε/4))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast (card_le_card (show badProfiles q h m ε ⊆ _ by
    intro j hj
    obtain ⟨inside,n,hn,bad⟩ := mem_filter.1 hj
    refine mem_filter.2 ⟨inside,?_⟩
    by_contra! good
    have small : (loss q j h+1/(q:ℝ)^h)/(1-loss q j h) ≤ ε := by
      apply (div_le_iff₀ (by linarith)).2
      have cross := mul_nonneg (sub_nonneg.2 he1) (show 0≤ε/4-loss q j h by linarith)
      have low := mul_nonneg (sub_nonneg.2 he1) (show 0≤ε by linarith)
      nlinarith [mul_le_mul_of_nonneg_left good.le he.le]
    rcases bad with x|⟨A,hA,free,opt,x⟩
    · have subadd := rothNumberNat_add_le n (q^(j+h)-n)
      rw [Nat.add_sub_of_le hn] at subadd
      have rest : (rothNumberNat (q^(j+h)):ℝ)-rothNumberNat n ≤ rothNumberNat (q^(j+h)-n) := by
        have hc : (rothNumberNat (q^(j+h)):ℝ) ≤ rothNumberNat n + (rothNumberNat (q^(j+h)-n):ℝ) := by exact_mod_cast subadd
        linarith
      exact x.not_ge ((profile_bound hq hn le_rfl rest).trans small)
    · obtain ⟨cap,rem⟩ := prefix_conditions (n:=n) hA free
      have rest : (rothNumberNat (q^(j+h)):ℝ)-(A∩range n).card ≤ rothNumberNat (q^(j+h)-n) := by
        rw [←opt]; exact_mod_cast (show (A.card:ℤ)-(A∩range n).card ≤ rothNumberNat (q^(j+h)-n) by omega)
      exact x.not_ge ((profile_bound hq hn (by exact_mod_cast cap) rest).trans small)))
end RothScales

namespace RothScales
open Finset Real Filter
open scoped Topology

private theorem prefix_count (q h m : ℕ) (ε : ℝ) :
    (badProfiles q 0 m ε).card ≤ h+(badProfiles q h m ε).card := by
  classical
  let s := badProfiles q 0 m ε
  have short : (s.filter (fun j => j<h)).card ≤ h := by
    apply (card_le_card (t:=range h) _).trans_eq (card_range h)
    intro j hj; exact mem_range.2 (mem_filter.1 hj).2
  have long : (s.filter (fun j => ¬j<h)).card ≤ (badProfiles q h m ε).card := by
    apply card_le_card_of_injOn (fun j => j-h)
    · intro j hj
      obtain ⟨js,jh⟩ := mem_filter.1 hj
      obtain ⟨jm,bad⟩ := mem_filter.1 (show j∈badProfiles q 0 m ε from js)
      refine mem_filter.2 ⟨mem_range.2 (by change j - h < m; have x:=mem_range.1 jm; omega),?_⟩
      simpa only [BadProfile,Nat.sub_add_cancel (Nat.le_of_not_gt jh),Nat.add_zero] using bad
    · intro x hx y hy eq
      have := (mem_filter.1 hx).2; have := (mem_filter.1 hy).2
      change x-h=y-h at eq
      omega
  have cnt := card_filter_add_card_filter_not (s:=s) (fun j => j<h)
  change s.card ≤ _; omega

private theorem count_tends_zero {f : ℕ→ℕ} {a c d : ℝ} {h : ℕ} (hc : 0<c) (ha : 0≤a) (hd : 0≤d)
    (bound : ∀ m, c*(f m:ℝ) ≤ c*h+a*Real.sqrt (((m+h:ℕ):ℝ)*d)) :
    Tendsto (fun m : ℕ => (f m:ℝ)/m) atTop (𝓝 0) := by
  let C := (h:ℝ) + a*Real.sqrt (2*d)/c
  apply squeeze_zero' (g:=fun m : ℕ => C/Real.sqrt (m:ℝ)) (Eventually.of_forall fun m => by positivity)
  · filter_upwards [eventually_ge_atTop (max h 1)] with m hm
    have hhm : (h:ℝ) ≤ m := by exact_mod_cast (show h ≤ m by omega)
    have one : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have mp : 0<(m:ℝ) := by linarith
    have sp := Real.sqrt_pos.2 mp
    have sone : 1 ≤ Real.sqrt (m:ℝ) := by simpa using Real.sqrt_le_sqrt one
    have root : Real.sqrt (((m+h:ℕ):ℝ)*d) ≤ Real.sqrt m*Real.sqrt (2*d) := by
      rw [←Real.sqrt_mul mp.le]; apply Real.sqrt_le_sqrt
      push_cast; nlinarith [mul_nonneg (sub_nonneg.2 hhm) hd]
    have base := (bound m).trans (add_le_add_right (mul_le_mul_of_nonneg_left root ha) _)
    have up : (f m:ℝ) ≤ C*Real.sqrt m := by
      apply (le_of_mul_le_mul_left (a:=c))
      · dsimp [C]; field_simp [hc.ne']; nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sone (by positivity : 0≤(h:ℝ))) hc.le]
      · exact hc
    calc
      _ ≤ C*Real.sqrt m / m := div_le_div_of_nonneg_right up mp.le
      _ = _ := by field_simp [sp.ne',mp.ne']; nlinarith [Real.sq_sqrt mp.le]
  · exact (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop C

/-- Quantitative statistical convergence to the linear prefix profile on all geometric
scales, simultaneously for the Roth number and for every extremal set. -/
theorem bad_profile_density_zero {q : ℕ} (hq : 2≤q) {ε : ℝ} (he : 0<ε) (he1 : ε≤1) :
    Tendsto (fun m : ℕ => ((badProfiles q 0 m ε).card:ℝ)/m) atTop (𝓝 0) := by
  have qr : 1<(q:ℝ) := by exact_mod_cast (show 1<q by omega)
  obtain ⟨h,amp⟩ := (tendsto_pow_atTop_atTop_of_one_lt qr).eventually_ge_atTop (4/ε) |>.exists
  have mesh : 1/(q:ℝ)^h ≤ ε/4 := by
    apply (div_le_iff₀ (pow_pos (by linarith) h)).2
    have := (div_le_iff₀ he).1 amp; linarith
  apply count_tends_zero (c:=ε/4) (a:=4*(h:ℝ)) (d:=Real.log q) (h:=h) (by positivity) (by positivity)
    (Real.log_nonneg qr.le)
  intro m
  have count : ((badProfiles q 0 m ε).card:ℝ) ≤ h+(badProfiles q h m ε).card := by exact_mod_cast prefix_count q h m ε
  have hi := profile_exceptions hq m he he1 mesh
  nlinarith [mul_le_mul_of_nonneg_left count (show 0≤ε/4 by positivity)]

/-- Density zero for scales admitting an extremizer with many underfilled AP cells. -/
theorem bad_partition_density_zero {q : ℕ} (hq : 2≤q) (h : ℕ) {δ η : ℝ} (hδ : 0<δ) (hη : 0<η) :
    Tendsto (fun m : ℕ => ((badPartitionScales q h m δ η).card:ℝ)/m) atTop (𝓝 0) := by
  apply count_tends_zero (c:=δ*η) (a:=4*(h:ℝ)) (d:=Real.log q) (h:=h) (by positivity) (by positivity)
    (Real.log_nonneg (by exact_mod_cast (show 1≤q by omega)))
  intro m
  have b := partition_exceptions hq h m hδ.le hη.le
  linarith [show 0≤δ*η*(h:ℝ) by positivity]
end RothScales

namespace RothScales
open Finset Filter
open scoped Topology

open Classical in
/-- The same exceptional set in the notation of the registered Erdős problem. -/
noncomputable def registeredBadProfiles (q m : ℕ) (ε : ℝ) : Finset ℕ :=
  (range m).filter fun j => ∃ n ≤ q^j,
    (ε < |(Erdos142.r 3 n:ℝ)/Erdos142.r 3 (q^j) - (n:ℝ)/(q:ℝ)^j|) ∨
    ∃ A : Finset ℕ, A⊆range (q^j) ∧ ThreeAPFree (A:Set ℕ) ∧ A.card=Erdos142.r 3 (q^j) ∧
      ε < |((A ∩ range n).card:ℝ)/Erdos142.r 3 (q^j) - (n:ℝ)/(q:ℝ)^j|

private theorem registered_eq (n : ℕ) : Erdos142.r 3 n = rothNumberNat n :=
  OMA.Bridge142.maxCard_three_eq_rothNumberNat n

theorem registered_profile_density_zero {q : ℕ} (hq : 2≤q) {ε : ℝ} (he : 0<ε) (he1 : ε≤1) :
    Tendsto (fun m : ℕ => ((registeredBadProfiles q m ε).card:ℝ)/m) atTop (𝓝 0) := by
  classical
  have eq (m : ℕ) : registeredBadProfiles q m ε = badProfiles q 0 m ε := by
    ext j
    rw [registeredBadProfiles,badProfiles,mem_filter,mem_filter]
    simp only [registered_eq,BadProfile,Nat.add_zero]
  simpa only [eq] using bad_profile_density_zero hq he he1
end RothScales

#print axioms RothScales.total_loss
#print axioms RothScales.exceptional_scales
#print axioms RothScales.underfilled_budget
#print axioms RothScales.partition_exceptions
#print axioms RothScales.profile_bound
#print axioms RothScales.profile_exceptions
#print axioms RothScales.bad_profile_density_zero
#print axioms RothScales.bad_partition_density_zero
#print axioms RothScales.registered_profile_density_zero
