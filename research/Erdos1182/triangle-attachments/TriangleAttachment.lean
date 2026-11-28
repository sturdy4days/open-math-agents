import Growth



/-! Attaching a triangle at a single vertex preserves triangle-goodness. -/

namespace BBHTriangle
open SimpleGraph Erdos1182

/-- Two new vertices and the three edges of their triangle with the anchor. -/
def extend {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n) : SimpleGraph (Fin (n+2)) :=
  BBHPendant.extend (BBHPendant.extend G a) 0 ⊔ edge 0 a.succ.succ

theorem connected {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected) (a : Fin n) :
    (extend G a).Connected :=
  (BBHPendant.connected (BBHPendant.connected hc a) 0).mono le_sup_left

theorem count {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n) :
    (extend G a).edgeSet.ncard = G.edgeSet.ncard+3 := by
  classical
  have fresh : ¬ (BBHPendant.extend (BBHPendant.extend G a) 0).Adj 0 a.succ.succ := by
    rintro (h | h)
    · obtain ⟨i,j,_,h0,_⟩ := (map_adj ..).mp h
      exact i.succ_ne_zero h0
    · rcases (edge_adj ..).mp h with ⟨q,_⟩
      rcases q with ⟨_,bad⟩|⟨bad,_⟩
      · exact a.succ_ne_zero (Fin.succ_injective _ bad)
      · exact (Fin.succ_ne_zero _) bad.symm
  have absent : s(0,a.succ.succ) ∉ (BBHPendant.extend (BBHPendant.extend G a) 0).edgeSet := fresh
  rw [extend,edgeSet_sup,edgeSet_edge_of_ne a.succ.succ_ne_zero.symm,Set.union_singleton,
    Set.ncard_insert_of_notMem absent,BBHPendant.count,BBHPendant.count]

theorem embed {n : ℕ} {V : Type*} (H : SimpleGraph V) (G : SimpleGraph (Fin n))
    (a : Fin n) (b : Fin n ↪ V) (x y : V)
    (hx : x ∉ Set.range b) (hy : y ∉ Set.range b)
    (base : ∀ i j, G.Adj i j → H.Adj (b i) (b j))
    (xy : H.Adj x y) (xa : H.Adj x (b a)) (ya : H.Adj y (b a)) : extend G a ⊑ H := by
  let c : Fin (n+1) ↪ V := ⟨Fin.cons y b,Fin.cons_injective_of_injective hy b.injective⟩
  have xc : x ∉ Set.range c := by
    rintro ⟨i,eq⟩
    refine Fin.cases ?_ (fun j h => hx ⟨j,h⟩) i eq
    exact fun h => xy.ne h.symm
  let d : Fin (n+2) ↪ V := ⟨Fin.cons x c,Fin.cons_injective_of_injective xc c.injective⟩
  apply isContained_iff_exists_le_comap.mpr ⟨d,?_⟩
  apply sup_le
  · apply sup_le
    · intro i j e
      obtain ⟨u,v,uv,rfl,rfl⟩ := (map_adj ..).mp e
      rcases uv with h|h
      · obtain ⟨i,j,ij,rfl,rfl⟩ := (map_adj ..).mp h
        exact base i j ij
      · rcases (edge_adj ..).mp h with ⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_⟩
        · exact ya
        · exact ya.symm
    · intro i j h
      rcases (edge_adj ..).mp h with ⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_⟩
      · exact xy
      · exact xy.symm
  · intro i j h
    rcases (edge_adj ..).mp h with ⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_⟩
    · exact xa
    · exact xa.symm

/-- Three vertices of a triangle-free graph contain a blue edge. -/
theorem blue_edge {V : Type*} [Fintype V] (C : SimpleGraph V) (tri : C.CliqueFree 3)
    (S : Finset V) (big : 3 ≤ S.card) : ∃ x ∈ S, ∃ y ∈ S, Cᶜ.Adj x y := by
  classical
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0<S.card)
  have two : 1 < (S.erase v).card := by rw [Finset.card_erase_of_mem hv]; omega
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp two
  obtain ⟨xv,xS⟩ := Finset.mem_erase.mp hx
  obtain ⟨yv,yS⟩ := Finset.mem_erase.mp hy
  by_cases e : C.Adj v x
  · by_cases f : C.Adj v y
    · exact ⟨x,xS,y,yS,ne,C.isIndepSet_neighborSet_of_triangleFree tri v e f ne⟩
    · exact ⟨v,hv,y,yS,yv.symm,f⟩
  · exact ⟨v,hv,x,xS,xv.symm,e⟩

theorem in_clique {V : Type*} [Fintype V] {n : ℕ} (G : SimpleGraph (Fin n))
    (H : SimpleGraph V) (S : Finset V) (cl : H.IsClique (S : Set V)) (big : n≤S.card) :
    G ⊑ H := by
  let i := (Fin.castLEEmb (big.trans_eq (Fintype.card_coe S).symm)).trans (Fintype.equivFin S).symm.toEmbedding
  exact ⟨⟨⟨fun u => (i u).val,fun e => cl (i _).property (i _).property
    (fun eq => e.ne (i.injective (Subtype.ext eq)))⟩,fun a b eq => i.injective (Subtype.ext eq)⟩⟩

end BBHTriangle

/- The bounded-degree case of adjoining a triangle at a prescribed vertex. -/

namespace BBHTriangle
open SimpleGraph Erdos1182

open scoped Classical in
theorem low {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} (hc : G.Connected)
    (goodG : IsTriangleGood G) (a : Fin n) (C : SimpleGraph (Fin (2*(n+2)-1)))
    (ht : C.CliqueFree 3) (degree : ∀ v, C.degree v ≤ n) : extend G a ⊑ Cᶜ := by
  classical
  let h := 2*(n+2)-1
  let ι := Fin.castLEEmb (show 2*n-1 ≤ h by dsimp [h]; omega)
  have sub : C.comap ι ⊑ C := (Embedding.comap ι C).isContained
  obtain ⟨old⟩ := (SmallTable.Dense.good_iff hn hc).mp goodG (C.comap ι) (ht.comap sub)
  let b := old.toEmbedding.trans ι
  have blue (i j) (e : G.Adj i j) : Cᶜ.Adj (b i) (b j) :=
    ⟨b.injective.ne e.ne,(old.toHom.map_adj e).2⟩
  let used := Finset.univ.map b
  have card : used.card = n := by simp [used]
  let N := Cᶜ.neighborFinset (b a)
  let free := N \ used
  have center : b a ∈ used := Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩
  have inc : insert (b a) N ⊆ free ∪ used := by
    intro z hz
    by_cases hu : z∈used
    · exact Finset.mem_union_right _ hu
    · have zn : z∈N := (Finset.mem_insert.mp hz).resolve_left (fun eq => hu (eq ▸ center))
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨zn,hu⟩)
  have sum := (Finset.card_le_card inc).trans (Finset.card_union_le _ _)
  have self := Cᶜ.notMem_neighborFinset_self (b a)
  have e : (insert (b a) N).card = Cᶜ.degree (b a)+1 := by
    rw [Finset.card_insert_of_notMem self,card_neighborFinset_eq_degree]
  rw [e,card] at sum
  have deg := C.degree_compl (b a)
  rw [Fintype.card_fin] at deg
  have bound := degree (b a)
  have size : 3 ≤ free.card := by omega
  obtain ⟨x,hx,y,hy,xy⟩ := blue_edge C ht free size
  have facts (z) (hz : z ∈ free) : z ∉ Set.range b ∧ Cᶜ.Adj z (b a) := by
    obtain ⟨near,out⟩ := Finset.mem_sdiff.mp hz
    refine ⟨?_,((Cᶜ.mem_neighborFinset _ _).mp near).symm⟩
    rintro ⟨i,rfl⟩
    exact out (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  exact embed Cᶜ G a b x y (facts x hx).1 (facts y hy).1 blue xy (facts x hx).2 (facts y hy).2

end BBHTriangle

/- The high-degree case of the triangle attachment argument. -/
namespace BBHTriangle
open SimpleGraph Erdos1182

/-- A red edge off S has an endpoint blue to at least two members of S. -/
private theorem neighbor_pair {V : Type*} [Fintype V] (C : SimpleGraph V) (tri : C.CliqueFree 3)
    (S : Finset V) (enough : 2 < S.card) (x y : V) (outsideX : x ∉ S) (outsideY : y ∉ S)
    (red : C.Adj x y) :
    ∃ w ∉ S, ∃ z ∈ S, ∃ t ∈ S, z≠t ∧ Cᶜ.Adj w z ∧ Cᶜ.Adj w t := by
  classical
  let seen (w : V) := S.filter fun z => Cᶜ.Adj w z
  have finish (w : V) (outside : w ∉ S) (two : 1 < (seen w).card) :
      ∃ w ∉ S, ∃ z ∈ S, ∃ t ∈ S, z≠t ∧ Cᶜ.Adj w z ∧ Cᶜ.Adj w t := by
    obtain ⟨z,hz,t,ht,ne⟩ := Finset.one_lt_card.mp two
    have hz' := Finset.mem_filter.mp hz
    have ht' := Finset.mem_filter.mp ht
    exact ⟨w,outside,z,hz'.1,t,ht'.1,ne,hz'.2,ht'.2⟩
  have sub : S ⊆ seen x ∪ seen y := by
    intro z hz
    have xn : x ≠ z := fun e => outsideX (e ▸ hz)
    have yn : y ≠ z := fun e => outsideY (e ▸ hz)
    by_cases zx : C.Adj z x
    · have zy : ¬ C.Adj z y := fun e => C.isIndepSet_neighborSet_of_triangleFree tri z zx e red.ne red
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,yn,fun e => zy e.symm⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,xn,fun e => zx e.symm⟩)
  have total := (Finset.card_le_card sub).trans (Finset.card_union_le (seen x) (seen y))
  by_cases two : 1 < (seen x).card
  · exact finish x outsideX two
  · exact finish y outsideY (by omega)

private theorem from_clique_plus {V : Type*} [Fintype V] {n : ℕ} (G : SimpleGraph (Fin n))
    (a : Fin n) (H : SimpleGraph V) (S : Finset V) (cl : H.IsClique (S : Set V))
    (size : S.card = n+1) (w z t : V) (outside : w ∉ S) (hz : z ∈ S) (ht : t ∈ S)
    (different : z≠t) (wz : H.Adj w z) (wt : H.Adj w t) : extend G a ⊑ H := by
  classical
  let U := S.erase z
  have count : n ≤ Fintype.card U := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hz, size]
    omega
  let i := (Fin.castLEEmb count).trans (Fintype.equivFin U).symm.toEmbedding
  let dest : U := ⟨t, Finset.mem_erase.mpr ⟨different.symm,ht⟩⟩
  let e := i.trans (Equiv.swap (i a) dest).toEmbedding
  let b : Fin n ↪ V := ⟨fun j => (e j).val,fun j k eq => e.injective (Subtype.ext eq)⟩
  have inU (j : Fin n) : b j ∈ S.erase z := (e j).property
  have anchor : b a = t := by
    change ((Equiv.swap (i a) dest) (i a)).val = t
    rw [Equiv.swap_apply_left]
  apply embed H G a b w z
  · rintro ⟨j,rfl⟩
    exact outside (Finset.mem_erase.mp (inU j)).2
  · rintro ⟨j,eq⟩
    exact (Finset.mem_erase.mp (inU j)).1 eq
  · intro j k adj
    exact cl (Finset.mem_erase.mp (inU j)).2 (Finset.mem_erase.mp (inU k)).2 (b.injective.ne adj.ne)
  · exact wz
  · rwa [anchor]
  · exact anchor ▸ cl hz ht different

open scoped Classical in
/-- A large red degree in a triangle-free host gives a blue copy of the triangle attachment. -/
theorem high {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (a : Fin n)
    (C : SimpleGraph (Fin (2*(n+2)-1))) (tri : C.CliqueFree 3)
    (large : ∃ v, n+1 ≤ C.degree v) : extend G a ⊑ Cᶜ := by
  classical
  obtain ⟨v,hv⟩ := large
  let S := C.neighborFinset v
  have cl : Cᶜ.IsClique (S : Set _) := by
    rw [isClique_compl]
    simpa only [S,coe_neighborFinset] using isIndepSet_neighborSet_of_triangleFree C tri v
  have size : n+1 ≤ S.card := by simpa only [S,card_neighborFinset_eq_degree] using hv
  by_cases enough : n+2 ≤ S.card
  · exact in_clique (extend G a) Cᶜ S cl enough
  have eq : S.card = n+1 := by omega
  let B := Sᶜ
  by_cases has : ∃ x ∈ B, ∃ y ∈ B, C.Adj x y
  · obtain ⟨x,hx,y,hy,red⟩ := has
    obtain ⟨w,wo,z,hz,t,ht,ne,wz,wt⟩ := neighbor_pair C tri S (by omega) x y
      (Finset.mem_compl.mp hx) (Finset.mem_compl.mp hy) red
    exact from_clique_plus G a Cᶜ S cl eq w z t wo hz ht ne wz wt
  · apply in_clique (extend G a) Cᶜ B
    · exact fun _ hx _ hy ne => ⟨ne,fun edge => has ⟨_,hx,_,hy,edge⟩⟩
    · rw [show B = Sᶜ from rfl, Finset.card_compl, Fintype.card_fin,eq]
      omega

end BBHTriangle

/- Triangle attachment gives a two-step recurrence for the extremal edge count. -/

namespace BBHTriangle
open SimpleGraph Erdos1182

theorem good {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} (hc : G.Connected)
    (goodG : IsTriangleGood G) (a : Fin n) : IsTriangleGood (extend G a) := by
  classical
  apply SmallTable.Sparse.sufficient (by omega) _ (connected hc a)
  intro C tri
  by_cases large : ∃ v, n+1 ≤ C.degree v
  · exact high hn G a C tri large
  · apply low hn hc goodG a C tri
    intro v
    exact Nat.le_of_not_gt (fun h => large ⟨v,h⟩)

/-- A new triangle contributes three edges for two additional vertices. -/
theorem f_add_two {n : ℕ} (hn : 2 ≤ n) : f n + 3 ≤ f (n+2) := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨T,_,hT⟩ := (connected_top : (⊤ : SimpleGraph (Fin n)).Connected).exists_isTree_le
  have start : (BBHPendant.counts n).Nonempty :=
    ⟨T.edgeSet.ncard,T,hT.connected,rfl,OMA.tree_triangle_good n hn T hT⟩
  obtain ⟨G,hc,size,hg⟩ := Nat.sSup_mem start (BBHPendant.bounded n)
  let a : Fin n := ⟨0,by omega⟩
  apply le_csSup (BBHPendant.bounded (n+2))
  exact ⟨extend G a,connected hc a,(count G a).trans (by rw [size]; rfl),good hn hc hg a⟩

/-- For k new vertices, use floor(k/2) triangles and a pendant edge when k is odd. -/
theorem growth {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : f n + k + k / 2 ≤ f (n+k) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using BBHPendant.f_succ hn
  | more k ih _ =>
    have next := f_add_two (n:=n+k) (by omega)
    have shift : (n+k)+2 = n+(k+2) := by omega
    rw [shift] at next
    omega

end BBHTriangle

#print axioms BBHTriangle.connected

#print axioms BBHTriangle.count

#print axioms BBHTriangle.low

#print axioms BBHTriangle.high

#print axioms BBHTriangle.good

#print axioms BBHTriangle.f_add_two

#print axioms BBHTriangle.growth
