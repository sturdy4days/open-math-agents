import Mathlib

/-! # Certifying a lower bound on exchanges in five-progression-free sets

If adding a prescribed triple T completes arithmetic progressions through
pairwise disjoint supports in W, avoiding all these progressions requires at
least one distinct deletion from W for each support.
-/
namespace FiveExchange
open Finset

def points (p : ℕ × ℕ) : Finset ℕ :=
  (range 5).image fun i => p.1 + i*p.2

def Free (B : Finset ℕ) : Prop := ∀ a d : ℕ, 0 < d → ¬points (a,d) ⊆ B

def Valid (W T : Finset ℕ) (ps : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ ps, 0 < p.2 ∧ points p ⊆ W ∪ T) ∧
    ps.Pairwise (fun p q => Disjoint (points p \ T) (points q \ T))

instance (W T : Finset ℕ) (ps : List (ℕ × ℕ)) : Decidable (Valid W T ps) := by
  unfold Valid
  infer_instance

/-- A packing certificate gives a lower bound on the number of old sites lost. -/
theorem loss_of_packing {W T B : Finset ℕ} (take : T ⊆ B) (free : Free B)
    (ps : List (ℕ × ℕ)) (valid : Valid W T ps) : ps.length ≤ (W \ B).card := by
  classical
  have hit (p : ℕ × ℕ) (hp : p ∈ ps) : ∃ x ∈ points p, x ∈ W \ B := by
    obtain ⟨pos,sub⟩ := valid.1 p hp
    obtain ⟨x,hx,miss⟩ := not_subset.mp (free p.1 p.2 pos)
    refine ⟨x,hx,mem_sdiff.mpr ⟨?_,miss⟩⟩
    rcases mem_union.mp (sub hx) with h|h
    · exact h
    · exact False.elim (miss (take h))
  let pick (p : ℕ × ℕ) := if h : p ∈ ps then (hit p h).choose else 0
  have hpick (p : ℕ × ℕ) (hp : p ∈ ps) : pick p ∈ points p ∧ pick p ∈ W \ B := by
    simpa only [pick,dif_pos hp] using (hit p hp).choose_spec
  have distinct : (ps.map pick).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply valid.2.imp_of_mem
    intro p q hp hq dis same
    have a := hpick p hp
    have b := hpick q hq
    have ain : pick p ∈ points p \ T := mem_sdiff.mpr ⟨a.1,fun h => (mem_sdiff.mp a.2).2 (take h)⟩
    have bin : pick q ∈ points q \ T := mem_sdiff.mpr ⟨b.1,fun h => (mem_sdiff.mp b.2).2 (take h)⟩
    exact disjoint_left.mp dis (same ▸ ain) bin
  have sub : (ps.map pick).toFinset ⊆ W \ B := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact (hpick p hp).2
  simpa [List.toFinset_card_of_nodup distinct] using card_le_card sub

end FiveExchange
