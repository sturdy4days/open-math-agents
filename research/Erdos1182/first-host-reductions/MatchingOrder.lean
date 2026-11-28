import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.Tuple.Basic

/-! A matching on an odd finite set embeds in the standard consecutive-pair matching. -/
namespace FirstBipartite
open Finset SimpleGraph
variable {α : Type*} [DecidableEq α]

theorem complementary_contacts {A B S : Finset α} {k : Nat}
    (aS : A ⊆ S) (bS : B ⊆ S) (dis : Disjoint A B) (card : S.card = 2*k)
    (a : k ≤ A.card) (b : k ≤ B.card) :
    A.card = k ∧ B.card = k ∧ A = S \ B ∧ B = S \ A := by
  have bound : A.card + B.card ≤ S.card := by
    rw [← card_union_of_disjoint dis]
    exact card_le_card (union_subset aS bS)
  have ea : A.card = k := by omega
  have eb : B.card = k := by omega
  refine ⟨ea,eb,eq_of_subset_of_card_le (fun v hv => mem_sdiff.mpr ⟨aS hv,disjoint_left.mp dis hv⟩) ?_,
    eq_of_subset_of_card_le (fun v hv => mem_sdiff.mpr ⟨bS hv,disjoint_left.mp dis.symm hv⟩) ?_⟩
  · rw [card_sdiff_of_subset bS,card,ea,eb]; omega
  · rw [card_sdiff_of_subset aS,card,ea,eb]; omega

/-- Label an odd matching, including its isolated vertices, so all edges are consecutive pairs. -/
theorem matching_order (G : SimpleGraph α) (k : Nat) (U : Finset α) (size : U.card = 2*k+1)
    (unique : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, G.Adj x y → G.Adj x z → y=z) :
    ∃ e : Fin (2*k+1) ↪ α, (∀ i, e i ∈ U) ∧
      ∀ i j, G.Adj (e i) (e j) → i.val/2 = j.val/2 := by
  classical
  induction k generalizing U with
  | zero =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
    refine ⟨⟨fun _ => x, fun i j _ => Fin.ext (by omega)⟩,fun _ => hx,?_⟩
    exact fun _ _ adj => (adj.ne rfl).elim
  | succ k ih =>
    obtain ⟨x,hx,y,hy,xy,safe⟩ : ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧
        ∀ z ∈ U, z ≠ x → z ≠ y → ¬ G.Adj x z ∧ ¬ G.Adj y z := by
      by_cases edge : ∃ x ∈ U, ∃ y ∈ U, G.Adj x y
      · obtain ⟨x,hx,y,hy,adj⟩ := edge
        exact ⟨x,hx,y,hy,adj.ne,fun z hz zx zy =>
          ⟨fun e => zy ((unique x hx z hz y hy e adj)),
           fun e => zx ((unique y hy z hz x hx e adj.symm))⟩⟩
      · obtain ⟨x,y,hx,hy,ne⟩ := one_lt_card_iff.mp (show 1 < U.card by omega)
        exact ⟨x,hx,y,hy,ne,fun z hz _ _ =>
          ⟨fun e => edge ⟨x,hx,z,hz,e⟩,fun e => edge ⟨y,hy,z,hz,e⟩⟩⟩
    let R := (U.erase x).erase y
    have yx : y ∈ U.erase x := mem_erase.mpr ⟨xy.symm,hy⟩
    have sr : R.card = 2*k+1 := by
      rw [show R = (U.erase x).erase y from rfl, card_erase_of_mem yx,card_erase_of_mem hx,size]
      omega
    have sub : R ⊆ U := fun _ h => (mem_erase.mp (mem_erase.mp h).2).2
    obtain ⟨f,hf,good⟩ := ih R sr (fun a ha b hb c hc => unique a (sub ha) b (sub hb) c (sub hc))
    have nx (i) : f i ≠ x := (mem_erase.mp (mem_erase.mp (hf i)).2).1
    have ny (i) : f i ≠ y := (mem_erase.mp (hf i)).1
    have off (i) := safe (f i) (sub (hf i)) (nx i) (ny i)
    let rest : Fin (2*k+2) → α := Fin.cons (α := fun _ => α) y (fun i => f i)
    let seq : Fin (2*k+3) → α := Fin.cons (α := fun _ => α) x rest
    have restInj : Function.Injective rest :=
      Fin.cons_injective_of_injective (fun ⟨i,eq⟩ => ny i eq) f.injective
    have seqInj : Function.Injective seq := Fin.cons_injective_of_injective (by
      rintro ⟨i,eq⟩
      refine Fin.cases (fun h => xy h.symm) (fun i h => nx i h) i eq) restInj
    refine ⟨⟨seq,seqInj⟩, ?_, ?_⟩
    · exact Fin.cases hx (Fin.cases hy (fun i => sub (hf i)))
    · intro i
      refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun u => ?_) a) i
      · intro j
        exact Fin.cases (fun _ => rfl) (fun a => Fin.cases (fun _ => by simp [Nat.mod_eq_of_lt (show 1 < 2*(k+1)+1 by omega)])
          (fun u adj => ((off u).1 adj).elim) a) j
      · intro j
        exact Fin.cases (fun _ => by simp [Nat.mod_eq_of_lt (show 1 < 2*(k+1)+1 by omega)]) (fun a => Fin.cases (fun _ => rfl)
          (fun u adj => ((off u).2 adj).elim) a) j
      · intro j
        exact Fin.cases (fun adj => ((off u).1 adj.symm).elim) (fun a => Fin.cases
          (fun adj => ((off u).2 adj.symm).elim) (fun v adj => by
            have h := good u v adj
            simp only [Fin.val_succ]
            omega) a) j
end FirstBipartite
#print axioms FirstBipartite.matching_order
