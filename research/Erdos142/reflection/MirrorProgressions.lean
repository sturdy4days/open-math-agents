import research.Erdos142.exchanges.ExchangePacking
import FormalConjectures.ErdosProblems.«142»

/-! # Reflection defects in five-progression-free sets

The sites are 0 through 2m, with centre m. Removing the unpaired sites
of A produces its largest reflection-invariant subset. Every removed
site occupies a distinct mirror pair to which a singleton could be added.
-/
namespace FiveMirror
open Finset FiveExchange
open scoped Classical

def flip (m x : ℕ) := 2*m-x
def fold (m x : ℕ) := min x (flip m x)
def core (m : ℕ) (A : Finset ℕ) := A.filter fun x => flip m x ∈ A
def singles (m : ℕ) (A : Finset ℕ) := A.filter fun x => flip m x ∉ A
def symmetric (m : ℕ) (A : Finset ℕ) : Prop := ∀ x ∈ A, flip m x ∈ A

noncomputable def eligible (m : ℕ) (C : Finset ℕ) :=
  ((range m) \ C).filter fun i => Free (insert i C) ∨ Free (insert (flip m i) C)

theorem flip_flip {m x : ℕ} (h : x ≤ 2*m) : flip m (flip m x)=x := by unfold flip; omega

theorem core_symmetric {A : Finset ℕ} {m : ℕ} (sub : A ⊆ range (2*m+1)) :
    symmetric m (core m A) := by
  intro x hx
  obtain ⟨ax,fx⟩ := mem_filter.mp hx
  have le := mem_range.mp (sub ax)
  exact mem_filter.mpr ⟨fx,by rwa [flip_flip (by omega)]⟩

theorem core_center (A : Finset ℕ) (m : ℕ) : m ∈ core m A ↔ m ∈ A := by
  rw [core,mem_filter,show flip m m=m by unfold flip; omega]
  simp

theorem core_size (A : Finset ℕ) (m : ℕ) : (core m A).card + (singles m A).card = A.card := by
  exact card_filter_add_card_filter_not (fun x => flip m x ∈ A)

private theorem free_sub {A B : Finset ℕ} (sub : B ⊆ A) (free : Free A) : Free B :=
  fun a d pos cover => free a d pos (cover.trans sub)

/-- Every singleton pair must be individually eligible on top of its symmetric core. -/
theorem singleton_budget {m : ℕ} {A : Finset ℕ} (sub : A ⊆ range (2*m+1)) (free : Free A) :
    (singles m A).card ≤ (eligible m (core m A)).card := by
  classical
  have bounded {x : ℕ} (hx : x ∈ A) : x ≤ 2*m := by have := mem_range.mp (sub hx); omega
  have inj : Set.InjOn (fold m) (singles m A : Set ℕ) := by
    intro x hx y hy eq
    obtain ⟨xa,xf⟩ := mem_filter.mp hx
    obtain ⟨ya,_⟩ := mem_filter.mp hy
    have xl := bounded xa
    have yl := bounded ya
    have alternatives : x=y ∨ y=flip m x := by unfold fold flip at *; omega
    exact alternatives.resolve_right (fun h => xf (h ▸ ya))
  have maps : (singles m A).image (fold m) ⊆ eligible m (core m A) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨xa,xf⟩ := mem_filter.mp hx
    have xl := bounded xa
    have ne : x ≠ m := by rintro rfl; apply xf; simpa [flip,show 2*x-x=x by omega] using xa
    have good : Free (insert x (core m A)) := free_sub (insert_subset xa (filter_subset _ _)) free
    have small : fold m x < m := by unfold fold flip; omega
    apply mem_filter.mpr
    by_cases left : x < m
    · have fl : fold m x=x := by unfold fold flip; omega
      rw [fl] at small ⊢
      exact ⟨mem_sdiff.mpr ⟨mem_range.mpr small,fun h => xf (mem_filter.mp h).2⟩,Or.inl good⟩
    · have fl : fold m x=flip m x := by unfold fold flip; omega
      rw [fl] at small ⊢
      exact ⟨mem_sdiff.mpr ⟨mem_range.mpr small,fun h => xf (mem_filter.mp h).1⟩,
        Or.inr (by rwa [flip_flip xl])⟩
  rw [←card_image_of_injOn inj]
  exact card_le_card maps

noncomputable def symMax (m : ℕ) (c : Bool) :=
  (((range (2*m+1)).powerset).filter fun T =>
    Free T ∧ symmetric m T ∧ (m ∈ T ↔ c=true)).sup card

/-- The symmetric optimum for the same central occupancy controls the defect
of every five-progression-free set, including asymmetric sets. -/
theorem defect_bound {m : ℕ} {A : Finset ℕ} (sub : A ⊆ range (2*m+1)) (free : Free A) :
    A.card ≤ symMax m (decide (m ∈ A)) + (singles m A).card := by
  classical
  have csub : core m A ⊆ A := filter_subset _ _
  have sz : (core m A).card ≤ symMax m (decide (m ∈ A)) := by
    apply le_sup
    exact mem_filter.mpr ⟨mem_powerset.mpr (csub.trans sub),free_sub csub free,
      core_symmetric sub,by simpa only [decide_eq_true_eq] using core_center A m⟩
  rw [←core_size A m]
  omega

def decoded (w : ℕ) := (range 117).filter fun x => w.testBit x
def centeredWord : ℕ := 160792332159714406194927315347488239
def offCenterWord : ℕ := 155433619512346326993097853606551287

private def starts (w d : ℕ) :=
  w &&& (w >>> d) &&& (w >>> (2*d)) &&& (w >>> (3*d)) &&& (w >>> (4*d))

private theorem free_of_empty_starts {w : ℕ} (test : ∀ d ∈ Icc 1 29, starts w d=0) :
    Free (decoded w) := by
  intro a d pos sub
  have term (i : ℕ) (hi : i < 5) : a+i*d ∈ decoded w :=
    sub (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)
  have upper := mem_range.mp (mem_filter.mp (term 4 (by decide))).1
  have eq := congrArg (fun n : ℕ => n.testBit a) (test d (mem_Icc.mpr ⟨pos,by omega⟩))
  have bit (i : ℕ) (hi : i < 5) : w.testBit (i*d+a) = true := by
    rw [Nat.add_comm]
    exact (mem_filter.mp (term i hi)).2
  have b₀ := bit 0 (by decide)
  have b₁ := bit 1 (by decide)
  simp only [Nat.zero_mul,Nat.zero_add] at b₀
  simp only [Nat.one_mul] at b₁
  simp [starts,b₀,b₁,bit 2 (by decide),bit 3 (by decide),bit 4 (by decide)] at eq

private theorem symmetric_bits {w : ℕ} (test : ∀ x ∈ range 117, w.testBit x = w.testBit (116-x)) :
    symmetric 58 (decoded w) := by
  intro x hx
  obtain ⟨lt,bit⟩ := mem_filter.mp hx
  apply mem_filter.mpr
  have xl := mem_range.mp lt
  exact ⟨mem_range.mpr (by unfold flip; omega), (test x lt) ▸ bit⟩

set_option maxRecDepth 10000 in
theorem centered_witness :
    Free (decoded centeredWord) ∧ symmetric 58 (decoded centeredWord) ∧
      (decoded centeredWord).card=61 ∧ 58 ∈ decoded centeredWord :=
  ⟨free_of_empty_starts (by decide),symmetric_bits (by decide),by decide,by decide⟩

set_option maxRecDepth 10000 in
theorem off_center_witness :
    Free (decoded offCenterWord) ∧ symmetric 58 (decoded offCenterWord) ∧
      (decoded offCenterWord).card=68 ∧ 58 ∉ decoded offCenterWord :=
  ⟨free_of_empty_starts (by decide),symmetric_bits (by decide),by decide,by decide⟩

/-- Each noncentral reflected pair in a symmetric set contributes twice. -/
theorem symmetric_size {m : ℕ} {A : Finset ℕ} (sub : A ⊆ range (2*m+1))
    (sym : symmetric m A) :
    A.card = 2*(A.filter (· < m)).card + if m ∈ A then 1 else 0 := by
  classical
  let L := A.filter (· < m)
  let R := A.filter (m < ·)
  have bounded {x : ℕ} (h : x ∈ A) : x ≤ 2*m := by have := mem_range.mp (sub h); omega
  have reflect : L.image (flip m)=R := by
    ext x
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      obtain ⟨ya,yl⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨sym y ya,by unfold flip; omega⟩
    · intro h
      obtain ⟨xa,xr⟩ := mem_filter.mp h
      have bound := bounded xa
      exact mem_image.mpr ⟨flip m x,mem_filter.mpr ⟨sym x xa,by unfold flip; omega⟩,
        flip_flip (bounded xa)⟩
  have inj : Set.InjOn (flip m) (L : Set ℕ) := by
    intro x hx y hy eq
    have := congrArg (flip m) eq
    rwa [flip_flip (bounded (mem_filter.mp hx).1),flip_flip (bounded (mem_filter.mp hy).1)] at this
  have equal : R.card=L.card := by rw [←reflect,card_image_of_injOn inj]
  have dis : Disjoint L R := disjoint_left.mpr fun _ x y =>
    (mem_filter.mp x).2.not_gt (mem_filter.mp y).2
  have notCenter : m ∉ L ∪ R := by simp [L,R]
  have sum := card_union_of_disjoint dis
  by_cases center : m ∈ A
  · have all : A = insert m (L ∪ R) := by
      ext x
      simp only [mem_insert,mem_union,L,R,mem_filter]
      by_cases eq : x=m
      · simpa [eq] using center
      · have side : x < m ∨ m < x := by omega
        tauto
    rw [if_pos center,all,card_insert_of_notMem notCenter]
    change (L ∪ R).card+1 = 2*((insert m (L ∪ R)).filter (· < m)).card+1
    rw [←all]
    change _=2*L.card+1
    omega
  · have all : A=L ∪ R := by
      ext x
      simp only [mem_union,L,R,mem_filter]
      by_cases eq : x=m
      · simp [eq,center]
      · have side : x < m ∨ m < x := by omega
        tauto
    rw [if_neg center]
    change A.card = 2*L.card+0
    have total := congrArg Finset.card all
    omega

/-- At cardinality 69 the parity of the number of unpaired sites determines
whether the centre is present. -/
theorem defect_parity_117 {A : Finset ℕ} (sub : A ⊆ range 117) (size : A.card=69) :
    (singles 58 A).card % 2 = if 58 ∈ A then 0 else 1 := by
  have csub : core 58 A ⊆ range (2*58+1) := (filter_subset _ _).trans sub
  have even := symmetric_size csub (core_symmetric sub)
  have total := core_size A 58
  simp only [core_center] at even
  by_cases centre : 58 ∈ A <;> simp [centre] at even ⊢ <;> omega

/-- Direct bridge from an ordinary zero-based progression-free set to
the one-based registered extremal function. -/
theorem registered_lower {N : ℕ} {A : Finset ℕ} (sub : A ⊆ range N) (free : Free A) :
    A.card ≤ Erdos142.r 5 N := by
  classical
  let shift := fun x : ℕ => x+1
  have inj : Set.InjOn shift (A : Set ℕ) := fun _ _ _ _ eq => Nat.add_right_cancel eq
  rw [←card_image_of_injOn inj]
  apply le_csSup
  · refine ⟨(Icc 1 N).card,?_⟩
    rintro _ ⟨B,inc,_,rfl⟩
    exact card_le_card inc
  refine ⟨A.image shift,?_,?_,rfl⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have lt := mem_range.mp (sub hx)
    apply mem_Icc.mpr
    unfold shift
    omega
  intro T inc
  rintro ⟨a,d,sz,rows⟩
  exfalso
  have term (i : ℕ) (hi : i < 5) : a+i*d ∈ T := by
    rw [rows]
    exact ⟨i,by exact_mod_cast hi,by simp⟩
  have pos : 0 < d := by
    by_contra! nonpos
    obtain rfl : d=0 := by omega
    have eq : T={a} := by
      rw [rows]
      ext x
      simp only [Set.mem_ofPred_eq,Set.mem_singleton_iff,smul_zero,add_zero,exists_prop]
      exact ⟨fun ⟨_,_,h⟩ => h.symm,fun h => ⟨0,by norm_num,h.symm⟩⟩
    rw [eq] at sz
    norm_num at sz
  obtain ⟨x,_,start⟩ := mem_image.mp (inc (term 0 (by decide)))
  change x+1=a+0*d at start
  apply free (a-1) d pos
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  obtain ⟨v,hv,eq⟩ := mem_image.mp (inc (term i (mem_range.mp hi)))
  change v+1=a+i*d at eq
  have same : a-1+i*d = v := by omega
  exact same ▸ hv

theorem r5_117_at_least_68 : 68 ≤ Erdos142.r 5 117 := by
  have h := registered_lower (A:=decoded offCenterWord) (N:=117) (filter_subset _ _) off_center_witness.1
  simpa only [off_center_witness.2.2.1] using h

end FiveMirror
