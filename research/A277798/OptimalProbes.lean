import OptimalData

namespace OMA.S_oeis_a277798.RuleOne

/-- Encode the 45 displayed positions through stage eight in increasing order
of stage, and within each stage from the origin to the right. -/
abbrev probePoint := Parallel.coordinates

/-- Every displayed position is represented in the indexing. -/
theorem probePoint_covers : ∀ t : Fin 9, ∀ k : Fin (t.val+1),
    ∃ i, probePoint i = (t.val,k.val) := by decide +kernel

/-- Reconstructing coordinates does not identify two different probes. -/
theorem probePoint_injective : Function.Injective probePoint := by
  change ∀ i j, probePoint i = probePoint j → i = j
  decide +kernel

/-- A probe agrees if its cell state equals the state seen for rule 1. -/
def probeAgrees (c : Fin 1024) (i : Fin 45) : Bool :=
  (Parallel.probeMask i).getLsbD c.val == (Parallel.probeMask i).getLsbD 1

theorem probeAgrees_iff (c : Fin 1024) (i : Fin 45) :
    probeAgrees c i = true ↔
    cell c (probePoint i).1 (probePoint i).2 0 = cell 1 (probePoint i).1 (probePoint i).2 0 := by
  unfold probeAgrees
  rw [← Parallel.probeMask_ok, beq_iff_eq]
  change (Parallel.evolution _ _ _).getLsbD c.val = (Parallel.evolution _ _ _).getLsbD (1 : Fin 1024).val ↔ _
  rw [Parallel.evolution_ok c, Parallel.evolution_ok (1 : Fin 1024)]
  rfl

/-- A finite set of measurements identifies rule 1's entire orbit family
among all 1,024 outer-totalistic rule codes. -/
def identifies (S : Finset (Fin 45)) : Prop :=
  ∀ c : Fin 1024, (∀ i ∈ S,
    cell c (probePoint i).1 (probePoint i).2 0 = cell 1 (probePoint i).1 (probePoint i).2 0) → crossOrbit c

private def codes : List ℕ := [1,9,17,25,257,265,273,281]
private def probes : List (Fin 45) := [2, 5, 6, 8, 31, 39]

set_option maxHeartbeats 5000000 in
private theorem sixTest : ∀ c : Fin 1024,
    (probes.all fun i => probeAgrees c i) = true → c.val ∈ codes := by decide +kernel

/-- Six probes suffice, at (stage, coordinate) equal to
(1,1), (2,2), (3,0), (3,2), (7,3) and (8,3). -/
theorem six_suffice : ∃ S : Finset (Fin 45), S.card = 6 ∧ identifies S := by
  refine ⟨probes.toFinset, by decide, ?_⟩
  intro c h
  apply (crossOrbit_iff c.isLt).2
  apply sixTest c
  exact List.all_eq_true.mpr (fun i hi => (probeAgrees_iff c i).2 (h i (List.mem_toFinset.mpr hi)))

private def groupA : Fin 4 → Fin 45 := ![1, 6, 15, 28]
private def groupB : Fin 5 → Fin 45 := ![4, 8, 17, 22, 30]
private def groupC : Fin 4 → Fin 45 := ![2, 7, 16, 29]

set_option maxHeartbeats 6000000 in
/-- Rules 3, 33, 49, 97 and 261 restrict every possible set of five probes
to five disjoint lists of positions. Two of these lists are singletons. -/
private theorem necessary : ∀ i : Fin 45,
    (probeAgrees 3 i = false → ∃ a, i = groupA a) ∧
    (probeAgrees 33 i = false → i = 31) ∧
    (probeAgrees 49 i = false → i = 39) ∧
    (probeAgrees 97 i = false → ∃ b, i = groupB b) ∧
    (probeAgrees 261 i = false → ∃ c, i = groupC c) := by decide +kernel

private def remaining (a : Fin 4) (b : Fin 5) (c : Fin 4) : Finset (Fin 45) :=
  {groupA a, 31, 39, groupB b, groupC c}

private theorem fiveDistinct : ∀ a b c, (remaining a b c).card = 5 := by decide +kernel

/-- For each of the remaining 4·5·4 possibilities the following case distinction picks one
competing rule that agrees at all five positions. -/
private def competitor (_ : Fin 4) (b : Fin 5) (c : Fin 4) : Fin 1024 :=
  if b = 0 ∨ b = 3 then 393 else if c = 0 then 457 else 141

set_option maxHeartbeats 8000000 in
private theorem survives : ∀ a b c,
    (competitor a b c).val ∉ codes ∧
    ∀ i ∈ remaining a b c, probeAgrees (competitor a b c) i = true := by decide +kernel

private theorem detects {S : Finset (Fin 45)} (h : identifies S)
    (c : Fin 1024) (outside : c.val ∉ codes) :
    ∃ i ∈ S, probeAgrees c i = false := by
  by_contra! none
  apply outside
  apply (crossOrbit_iff c.isLt).1
  exact h c (fun i hi => (probeAgrees_iff c i).1 (Bool.eq_true_of_not_eq_false (none i hi)))

/-- Every identifying set of probes drawn from stages zero through eight
has at least six elements. -/
theorem six_necessary {S : Finset (Fin 45)} (h : identifies S) : 6 ≤ S.card := by
  by_contra! small
  obtain ⟨i,hi,di⟩ := detects h 3 (by decide)
  obtain ⟨j,hj,dj⟩ := detects h 33 (by decide)
  obtain ⟨k,hk,dk⟩ := detects h 49 (by decide)
  obtain ⟨l,hl,dl⟩ := detects h 97 (by decide)
  obtain ⟨m,hm,dm⟩ := detects h 261 (by decide)
  obtain ⟨a,rfl⟩ := (necessary i).1 di
  obtain rfl := (necessary j).2.1 dj
  obtain rfl := (necessary k).2.2.1 dk
  obtain ⟨b,rfl⟩ := (necessary l).2.2.2.1 dl
  obtain ⟨c,rfl⟩ := (necessary m).2.2.2.2 dm
  have sub : remaining a b c ⊆ S := by
    simpa only [remaining, Finset.insert_subset_iff, Finset.singleton_subset_iff] using
      And.intro hi ⟨hj, hk, hl, hm⟩
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [fiveDistinct]; omega)
  have rival := survives a b c
  exact rival.1 ((crossOrbit_iff (competitor a b c).isLt).1
    (h (competitor a b c) (fun i hi => (probeAgrees_iff _ _).1 (rival.2 i (eq.symm ▸ hi)))))

end OMA.S_oeis_a277798.RuleOne
