import FormalConjectures.ErdosProblems.«1182»
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.ByContra
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Combinatorics.Colex

/-!
# Final sparse extension cases at orders eleven and twelve

These are partial formal results for the small-values table of Erdős 1182.
The graph templates and their numbers of edges come from Stephan Brandt,
Gunnar Brinkmann and Thomas Harmuth, *All Ramsey numbers r(K₃,G) for
connected graphs of order 9* (1998). The masks agree with the Left to
Solve R2 reduction for the formal table. The deletion arguments and
finite certificates below verify the last stages of the sparse placement
calculation. All numerical witnesses are checked inside Lean.
-/

/- A maximum-degree deletion can be iterated while retaining the edge budget
needed by the 11- and 12-vertex sparse catalogues. -/

namespace SparsePlacement
open SimpleGraph
open scoped Classical

private theorem edges_of_delete {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    [DecidableRel G.Adj] :
    (G.induce ({v}ᶜ : Set V)).edgeSet.ncard + G.degree v = G.edgeSet.ncard := by
  classical
  rw [← Set.fintypeCard_eq_ncard, ← SimpleGraph.edgeFinset_card,
    G.card_edgeFinset_induce_compl_singleton, G.card_edgeFinset_deleteIncidenceSet]
  rw [Nat.sub_add_cancel (G.degree_le_card_edgeFinset v)]
  rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard]

private theorem remaining_degree_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (u : ({v}ᶜ : Set V)) :
    (G.induce ({v}ᶜ : Set V)).degree u ≤ G.degree u.val := by
  classical
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  apply Fintype.card_le_of_injective
    (fun a : (G.induce ({v}ᶜ : Set V)).neighborSet u =>
      (⟨a.val.val, a.property⟩ : G.neighborSet u.val))
  exact fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z => z.val) h))

/-- If each vertex can pay for every remaining deletion from the current
budget, deleting a maximum-degree vertex preserves that inequality at one
higher deletion depth. -/
theorem viable_deletion {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r q : ℕ}
    (budget : ∀ u, G.edgeSet.ncard + r * G.degree u ≤ q) :
    ∃ v : V, (∀ u, G.degree u ≤ G.degree v) ∧
      (G.induce ({v}ᶜ : Set V)).edgeSet.ncard + G.degree v = G.edgeSet.ncard ∧
      ∀ u : ({v}ᶜ : Set V), (G.induce ({v}ᶜ : Set V)).edgeSet.ncard +
        (r+1) * (G.induce ({v}ᶜ : Set V)).degree u ≤ q := by
  classical
  obtain ⟨v,_,maximal⟩ := Finset.univ.exists_max_image (fun i => G.degree i) Finset.univ_nonempty
  have hmax (u : V) := maximal u (Finset.mem_univ u)
  have e := edges_of_delete G v
  refine ⟨v,hmax,e,fun u => ?_⟩
  have le := (remaining_degree_le G v u).trans (hmax u.val)
  calc
    _ ≤ (G.induce ({v}ᶜ : Set V)).edgeSet.ncard + (r+1) * G.degree v :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _
    _ = G.edgeSet.ncard + r * G.degree v := by
      rw [Nat.add_mul, Nat.one_mul, ← e]
      ac_rfl
    _ ≤ q := budget v

end SparsePlacement

/- Checked sparse edge cutoffs at all orders in the two BBH placement censuses. -/
namespace SparsePlacement
open SimpleGraph
open scoped Classical

/-- Cardinality and degree bounds after deleting a maximum-degree vertex. -/
theorem deletion_step {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n lower upper r q : ℕ} (size : Fintype.card V = n)
    (few : G.edgeSet.ncard ≤ upper)
    (adjacentCaps : ∀ e d : ℕ, e≤upper → 2*e≤n*d → e-d≤lower)
    (budget : ∀ u, G.edgeSet.ncard + r * G.degree u ≤ q) :
    ∃ v : V, (∀ u, G.degree u ≤ G.degree v) ∧
      (G.induce ({v}ᶜ : Set V)).edgeSet.ncard ≤ lower ∧
      ∀ u : ({v}ᶜ : Set V), (G.induce ({v}ᶜ : Set V)).edgeSet.ncard +
        (r+1) * (G.induce ({v}ᶜ : Set V)).degree u ≤ q := by
  classical
  obtain ⟨v,greatest,card,viable⟩ := viable_deletion G budget
  have sum : 2 * G.edgeSet.ncard ≤ n * G.degree v := by
    have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => greatest i)
    have ds : 2 * G.edgeFinset.card ≤ n * G.degree v := by
      simpa [G.sum_degrees_eq_twice_card_edges, size] using sum
    rwa [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard] at ds
  exact ⟨v,greatest,by simpa [←card] using adjacentCaps _ _ few sum,viable⟩

def smallCaps11 : Fin 11 → ℕ := ![0,0,0,1,3,5,7,10,14,18,23]
def smallCaps12 : Fin 12 → ℕ := ![0,0,0,1,2,4,6,9,12,15,19,23]

/-- On deleting from order k+2 to k+1, the maximum-degree inequality implies
the preceding sharp edge cutoff in the eleven-vertex table. -/
theorem successive_eleven (k : Fin 10) (e d : ℕ)
    (few : e ≤ smallCaps11 k.succ) (handshake : 2*e ≤ (k.val+2)*d) :
    e-d ≤ smallCaps11 k.castSucc := by
  fin_cases k <;> simp [smallCaps11] at few handshake ⊢ <;> omega

/-- On deleting from order k+2 to k+1, the same inference yields the
twelve-vertex table. -/
theorem successive_twelve (k : Fin 11) (e d : ℕ)
    (few : e ≤ smallCaps12 k.succ) (handshake : 2*e ≤ (k.val+2)*d) :
    e-d ≤ smallCaps12 k.castSucc := by
  fin_cases k <;> simp [smallCaps12] at few handshake ⊢ <;> omega

end SparsePlacement

/- The last twelve-vertex placement step. Every extension of the lone
eleven-vertex catalogue survivor with at most 23 edges embeds in the
48-edge Brandt–Brinkmann–Harmuth template with mask 40564825856395375891792278241302. -/

namespace SparsePlacement
open SimpleGraph

/-- A triangular bit mask uses the order 01, 02, 12, 03, 13, 23, … . -/
def graphOfMask (n m : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ m.testBit ((max i.val j.val).choose 2 + min i.val j.val) = true
  symm := ⟨fun i j h => ⟨h.1.symm,by simpa only [min_comm j.val i.val, max_comm j.val i.val] using h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

instance (n m : ℕ) : DecidableRel (graphOfMask n m).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

private abbrev base := graphOfMask 12 20565442790836781
private abbrev lower := graphOfMask 12 24844406588857010733
private def attachment : Fin 5 → Fin 12 := ![0,4,5,7,9]
private def upper : Fin 5 → ℕ :=
  ![73735484143591115309,73195052188306655789,72618591436003232301,
    69159826922182691373,55324768866900527661]
private def label : Fin 5 → Fin 12 → Fin 12 :=
  ![![6,9,0,11,1,4,7,3,8,2,5,10],
    ![1,8,0,9,6,3,7,4,11,2,5,10],
    ![1,9,0,7,3,6,11,4,8,2,5,10],
    ![3,8,0,7,1,4,9,6,11,2,5,10],
    ![1,9,0,8,2,5,7,4,11,6,3,10]]

private theorem lower_edges : ∀ i j : Fin 12, lower.Adj i j →
    (i<11 ∧ j<11 ∧ base.Adj i j) ∨
    ∃ k, (i=11 ∧ j=attachment k) ∨ (j=11 ∧ i=attachment k) := by decide +kernel

private theorem upper_edges : ∀ k : Fin 5, ∀ i j : Fin 12, i≠j →
    (i<11 → j<11 → base.Adj i j) →
    ¬ (i=11 ∧ j=attachment k) → ¬ (j=11 ∧ i=attachment k) →
    (graphOfMask 12 (upper k)).Adj i j := by decide +kernel

private theorem labels : ∀ k : Fin 5, (∀ i j, label k i = label k j → i=j) ∧
    ∀ i j, (graphOfMask 12 (upper k)).Adj i j →
      (40564825856395375891792278241302 : ℕ).testBit
        ((min (label k i) (label k j)).val*12+(max (label k i) (label k j)).val) = false := by
  decide +kernel

/-- The degree restriction used during catalogue generation is unnecessary at
this last step. Nineteen edges lie in the eleven-vertex prefix. At least one
of five distinguished edges to the remaining vertex must therefore be absent. -/
theorem twelve_from_last_parent (G : SimpleGraph (Fin 12))
    (prefixData : ∀ i j : Fin 12, i<11 → j<11 →
      (G.Adj i j ↔ (graphOfMask 12 20565442790836781).Adj i j))
    (edges : G.edgeSet.ncard ≤ 23) :
    ∃ e : Fin 12 ↪ Fin 12, ∀ i j, G.Adj i j →
      (40564825856395375891792278241302 : ℕ).testBit
        ((min (e i) (e j)).val*12+(max (e i) (e j)).val) = false := by
  have missing : ∃ k : Fin 5, ¬G.Adj 11 (attachment k) := by
    by_contra! all
    have sub : lower ≤ G := by
      intro i j a
      rcases lower_edges i j a with ⟨hi,hj,e⟩ | ⟨k,h⟩
      · exact (prefixData _ _ hi hj).2 e
      · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact all k
        · exact (all k).symm
    have bound := (Set.ncard_le_ncard (edgeSet_mono sub)).trans edges
    have card : lower.edgeFinset.card = 24 := by decide +kernel
    rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard] at card
    omega
  obtain ⟨k,hk⟩ := missing
  refine ⟨⟨label k,fun _ _ => (labels k).1 _ _⟩,fun i j e => (labels k).2 i j ?_⟩
  apply upper_edges k i j e.ne (fun a b => (prefixData _ _ a b).1 e)
  · rintro ⟨rfl,rfl⟩; exact hk e
  · rintro ⟨rfl,rfl⟩; exact hk e.symm

end SparsePlacement

/- Soundness of finite last-vertex neighborhood covers. -/
set_option maxRecDepth 8192
namespace SparsePlacement
open SimpleGraph Finset

abbrev Row11 := ℕ × ℕ × ℕ

def target11 (tag : ℕ) : ℕ :=
  if tag=1 then 9444734656926049394710 else 158495020111019088292975255562

def rep11 (r : Row11) (i : Fin 11) : Fin 11 := Fin.ofNat 11 ((r.2.2 >>> (4*i.val)) % 16)

def upper11 (p : ℕ) (r : Row11) (i j : Fin 11) : Prop :=
  i≠j ∧ (if i=10 then r.1.testBit j.val=false else if j=10 then r.1.testBit i.val=false
          else (graphOfMask 11 p).Adj i j)

instance (p : ℕ) (r : Row11) (i j : Fin 11) : Decidable (upper11 p r i j) := by
  unfold upper11; infer_instance

def valid11 (p : ℕ) (r : Row11) : Prop :=
  if r.2.1=0 then
    (∃ i : Fin 11, r.2.2.testBit i.val=false) ∧
    (∃ j : Fin 11, r.2.2.testBit j.val=true) ∧
    ∀ i j, upper11 p r i j → r.2.2.testBit i.val=r.2.2.testBit j.val
  else
    (∀ i j, rep11 r i=rep11 r j → i=j) ∧
    ∀ i j, upper11 p r i j →
      (target11 r.2.1).testBit ((min (rep11 r i) (rep11 r j)).val*11+
        (max (rep11 r i) (rep11 r j)).val) = false

instance (p : ℕ) (r : Row11) : Decidable (valid11 p r) := by
  unfold valid11; infer_instance

def covers11 (cap : ℕ) (rows : List Row11) : Bool :=
  (List.range 1024).all fun s => decide (cap < s.bitIndices.length) ||
    rows.any (fun r => decide (r.1 &&& s = 0))

private theorem neighbor_code (G : SimpleGraph (Fin 11)) [DecidableRel G.Adj] :
    ∃ s : ℕ, s<1024 ∧ s.bitIndices.length=G.degree 10 ∧
      ∀ i : Fin 11, s.testBit i.val=true ↔ G.Adj 10 i := by
  let I := (G.neighborFinset 10).image Fin.val
  let s := ∑ j ∈ I, 2^j
  have bits : s.bitIndices.toFinset = I := by simp [s]
  have size := congrArg Finset.card bits
  rw [List.toFinset_card_of_nodup Nat.bitIndices_nodup] at size
  have ic : I.card=G.degree 10 := by
    dsimp [I]
    rw [Finset.card_image_of_injective _ Fin.val_injective, SimpleGraph.card_neighborFinset_eq_degree]
  refine ⟨s,?_,size.trans ic,?_⟩
  · have incl : I ⊆ range 10 := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have edge := (G.mem_neighborFinset _ _).mp hi
      have h : i ≠ 10 := edge.ne.symm
      apply mem_range.mpr
      have hv := i.isLt
      have ne : i.val≠10 := fun eq => h (Fin.ext eq)
      omega
    have bound := sum_le_sum_of_subset_of_nonneg incl (f:=fun j => (2:ℕ)^j) (fun _ _ _ => Nat.zero_le _)
    have eq : (∑ j ∈ range 10, (2:ℕ)^j) = 1023 := by decide +kernel
    exact Nat.lt_of_le_of_lt bound (eq ▸ Nat.lt_succ_self 1023)
  · intro i
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset, bits]
    constructor
    · intro h
      obtain ⟨j,hj,eq⟩ := mem_image.mp h
      exact Fin.ext eq ▸ (G.mem_neighborFinset 10 j).mp hj
    · intro h
      exact mem_image.mpr ⟨i,(G.mem_neighborFinset 10 i).mpr h,rfl⟩

theorem eleven_from_row_cover (p cap : ℕ) (rows : List Row11)
    (shapes : (graphOfMask 11 p).edgeFinset.card + cap = 23)
    (mappings : rows.all (fun r => decide (valid11 p r)) = true)
    (cover : covers11 cap rows = true)
    (G : SimpleGraph (Fin 11)) (conn : G.Connected)
    (prefixData : G.deleteIncidenceSet 10 = graphOfMask 11 p)
    (edges : G.edgeSet.ncard ≤ 23) :
    ∃ m ∈ ([9444734656926049394710,158495020111019088292975255562] : List ℕ),
      ∃ e : Fin 11 ↪ Fin 11, ∀ i j, G.Adj i j →
        m.testBit ((min (e i) (e j)).val*11+(max (e i) (e j)).val) = false := by
  classical
  obtain ⟨s,lim,deg,bits⟩ := neighbor_code G
  have count := congrArg (fun H : SimpleGraph (Fin 11) => H.edgeSet.ncard) prefixData
  rw [← Set.fintypeCard_eq_ncard, ← SimpleGraph.edgeFinset_card, G.card_edgeFinset_deleteIncidenceSet] at count
  have e := G.degree_le_card_edgeFinset (10 : Fin 11)
  have total : G.edgeFinset.card=G.edgeSet.ncard := by rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard]
  have pc : (graphOfMask 11 p).edgeFinset.card=(graphOfMask 11 p).edgeSet.ncard := by
    rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard]
  have slim : s.bitIndices.length ≤ cap := by omega
  unfold covers11 at cover
  have row := (List.all_eq_true.mp cover) s (List.mem_range.mpr lim)
  simp only [decide_eq_false (Nat.not_lt_of_ge slim),Bool.false_or,List.any_eq_true,decide_eq_true_eq] at row
  obtain ⟨r,mem,dis⟩ := row
  have shape := of_decide_eq_true ((List.all_eq_true.mp mappings) r mem)
  have ok (i j : Fin 11) (a : G.Adj i j) : upper11 p r i j := by
    have off (k : Fin 11) (adj : G.Adj 10 k) : r.1.testBit k.val = false := by
      have z := congrArg (fun w : ℕ => w.testBit k.val) dis
      simpa [Nat.testBit_and,(bits k).2 adj] using z
    refine ⟨a.ne,?_⟩
    split
    · rename_i h; subst i; exact off j a
    · rename_i hi
      split
      · rename_i h; subst j; exact off i a.symm
      · rename_i hj
        rw [←prefixData,deleteIncidenceSet_adj]; exact ⟨a,hi,hj⟩
  unfold valid11 at shape
  split at shape
  · obtain ⟨⟨u,hu⟩,⟨v,hv⟩,stay⟩ := shape
    have constant {x y : Fin 11} (walk : G.Walk x y) : r.2.2.testBit x.val=r.2.2.testBit y.val := by
      induction walk with
      | nil => rfl
      | cons edge _ ih => exact (stay _ _ (ok _ _ edge)).trans ih
    obtain ⟨path⟩ := conn.preconnected u v
    have no := constant path
    simp [hu,hv] at no
  · obtain ⟨inj,cert⟩ := shape
    have memTarget (t : ℕ) : target11 t ∈ ([9444734656926049394710,158495020111019088292975255562] : List ℕ) := by
      unfold target11; split <;> simp
    exact ⟨_,memTarget _,⟨rep11 r,fun _ _ => inj _ _⟩,fun i j a => cert i j (ok i j a)⟩

end SparsePlacement

/- Explicit certificates for the final eleven-vertex extension step. -/
namespace SparsePlacement
open SimpleGraph

def parents11 : List ℕ := [1605631,135299071,34635775,34360819711,1081343,51673858047,17626680033279,8830587011071,34493988863,17592320294911,134250495,32767,28639044305919,26422640425919,2454876023,87874423,10826897069,558435227309]

private def rows0 : List Row11 := [(896,0,896), (352,1,7164315473155), (336,1,7164318422275), (264,1,8251750573315), (260,1,8251750569475), (258,1,8251750568035), (1,1,9282542719075), (272,1,7976436274435), (608,1,6906617435395), (592,1,6906620384515), (200,1,495039617125), (196,1,495039644005), (194,1,495039645205), (528,1,7783162746115), (40,1,5910701943175), (36,1,5910701970055), (34,1,5910701971495), (12,1,5910708175495), (10,1,5910708176935), (6,1,5910708192295), (208,1,7152238826755)]

private theorem row0 (G : SimpleGraph (Fin 11)) (hc : G.Connected)
    (deleted : G.deleteIncidenceSet 10 = graphOfMask 11 1605631) (edges : G.edgeSet.ncard ≤ 23) :
    ∃ m ∈ ([9444734656926049394710,158495020111019088292975255562] : List ℕ),
      ∃ e : Fin 11 ↪ Fin 11, ∀ i j, G.Adj i j →
        m.testBit ((min (e i) (e j)).val*11+(max (e i) (e j)).val)=false :=
  eleven_from_row_cover 1605631 6 rows0 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) G hc deleted edges

private def rows1 : List Row11 := [(768,0,768), (224,1,7152235877635), (208,1,495039125605), (200,1,495039617125), (196,1,495039644005), (194,1,495039645205), (193,1,495039645265), (48,1,5512074799495), (40,1,5512075291015), (36,1,5512075317895), (34,1,5512075319335), (33,1,5512075319410), (24,1,5512081189255), (20,1,5512081216135), (18,1,5512081217575), (17,1,5512081217650), (12,1,5512081523335), (10,1,5512081524775), (9,1,5512081524850), (6,1,5512081540135), (5,1,5512081540210), (3,1,5512081540930)]

private theorem row1 (G : SimpleGraph (Fin 11)) (hc : G.Connected)
    (deleted : G.deleteIncidenceSet 10 = graphOfMask 11 135299071) (edges : G.edgeSet.ncard ≤ 23) :
    ∃ m ∈ ([9444734656926049394710,158495020111019088292975255562] : List ℕ),
      ∃ e : Fin 11 ↪ Fin 11, ∀ i j, G.Adj i j →
        m.testBit ((min (e i) (e j)).val*11+(max (e i) (e j)).val)=false :=
  eleven_from_row_cover 135299071 6 rows1 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) G hc deleted edges

private def rows2 : List Row11 := [(768,0,768), (608,1,6906617435395), (208,1,7152238826755), (200,1,495039617125), (196,1,495039644005), (194,1,495039645205), (193,1,495039645265), (144,1,8263829984515), (40,1,5910701943160), (36,1,5910701970040), (34,1,5910701971240), (33,1,5910701971330), (12,1,5910708175495), (10,1,5910708176935), (9,1,5910708177010), (6,1,5910708192295), (5,1,5910708192370), (3,1,5910708193090), (24,1,5910204524920), (20,1,5910204551800), (18,1,5910204553000), (17,1,5910204553090), (352,1,7164315473155)]

private theorem row2 (G : SimpleGraph (Fin 11)) (hc : G.Connected)
    (deleted : G.deleteIncidenceSet 10 = graphOfMask 11 34635775) (edges : G.edgeSet.ncard ≤ 23) :
    ∃ m ∈ ([9444734656926049394710,158495020111019088292975255562] : List ℕ),
      ∃ e : Fin 11 ↪ Fin 11, ∀ i j, G.Adj i j →
        m.testBit ((min (e i) (e j)).val*11+(max (e i) (e j)).val)=false :=
  eleven_from_row_cover 34635775 6 rows2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) G hc deleted edges

private def rows3 : List Row11 := [(896,0,896), (352,1,7164315473155), (272,1,8251750388995), (264,1,8251750573315), (260,1,8251750569475), (258,1,8251750568035), (1,1,9282542719075), (608,1,6906617435395), (208,1,7152238826755), (200,1,7152238949635), (196,1,7152238941955), (194,1,7152238940275), (48,1,5910701451655), (40,1,5910701943175), (36,1,5910701970055), (34,1,5910701971495), (24,1,5910707841415), (20,1,5910707868295), (18,1,5910707869735), (12,1,5910708175495), (10,1,5910708176935), (6,1,5910708192295)]

private theorem row3 (G : SimpleGraph (Fin 11)) (hc : G.Connected)
    (deleted : G.deleteIncidenceSet 10 = graphOfMask 11 34360819711) (edges : G.edgeSet.ncard ≤ 23) :
    ∃ m ∈ ([9444734656926049394710,158495020111019088292975255562] : List ℕ),
      ∃ e : Fin 11 ↪ Fin 11, ∀ i j, G.Adj i j →
        m.testBit ((min (e i) (e j)).val*11+(max (e i) (e j)).val)=false :=
  eleven_from_row_cover 34360819711 6 rows3 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) G hc deleted edges

private def rows4 : List Row11 := [(896,0,896), (768,0,768), (640,0,640), (608,1,6906617435395), (16,1,9282542343430), (8,1,9282542712070), (4,1,9282542719750), (2,1,9282542719030), (1,1,9282542719075), (384,0,384), (352,1,7164315473155), (224,1,7152235877635)]

private theorem row4 (G : SimpleGraph (Fin 11)) (hc : G.Connected)
    (deleted : G.deleteIncidenceSet 10 = graphOfMask 11 1081343) (edges : G.edgeSet.ncard ≤ 23) :
    ∃ m ∈ ([9444734656926049394710,158495020111019088292975255562] : List ℕ),
      ∃ e : Fin 11 ↪ Fin 11, ∀ i j, G.Adj i j →
        m.testBit ((min (e i) (e j)).val*11+(max (e i) (e j)).val)=false :=
  eleven_from_row_cover 1081343 7 rows4 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) G hc deleted edges

private def rows5 : List Row11 := [(224,1,237332240485), (208,1,237341087845), (200,1,237341579365), (196,1,237341606245), (194,1,237341607445), (193,1,237341607505), (176,1,228006734215), (168,1,228007225735), (164,1,228007252615), (162,1,228007254055), (161,1,228007254130), (152,1,228013123975), (148,1,228013150855), (146,1,228013152295), (145,1,228013152370), (140,1,228013458055), (138,1,228013459495), (137,1,228013459570), (134,1,228013474855), (133,1,228013474930), (131,1,228013475650), (112,1,229265025415), (104,1,229265516935), (100,1,229265543815), (98,1,229265545255), (97,1,229265545330), (88,1,229271415175), (84,1,229271442055), (82,1,229271443495), (81,1,229271443570), (76,1,229271749255), (74,1,229271750695), (73,1,229271750770), (70,1,229271766055), (69,1,229271766130), (67,1,229271766850), (280,1,211906996615), (276,1,211907023495), (274,1,211907024935), (273,1,211907025010), (268,1,211907330695), (266,1,211907332135), (265,1,211907332210), (262,1,211907347495), (261,1,211907347570), (259,1,211907348290), (12,1,5567949652615), (10,1,5567949654055), (9,1,5567949654130), (6,1,5567949669415), (5,1,5567949669490), (3,1,5567949670210)]

private theorem row5 (G : SimpleGraph (Fin 11)) (hc : G.Connected)
    (deleted : G.deleteIncidenceSet 10 = graphOfMask 11 51673858047) (edges : G.edgeSet.ncard ≤ 23) :
    ∃ m ∈ ([9444734656926049394710,158495020111019088292975255562] : List ℕ),
      ∃ e : Fin 11 ↪ Fin 11, ∀ i j, G.Adj i j →
        m.testBit ((min (e i) (e j)).val*11+(max (e i) (e j)).val)=false :=
  eleven_from_row_cover 51673858047 5 rows5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) G hc deleted edges

private def rows6 : List Row11 := [(224,1,237332240485), (208,1,237341087845), (200,1,237341579365), (196,1,237341606245), (194,1,237341607445), (193,1,237341607505), (48,1,5512074799495), (40,1,5512075291015), (36,1,5512075317895), (34,1,5512075319335), (33,1,5512075319410), (24,1,5512081189255), (20,1,5512081216135), (18,1,5512081217575), (17,1,5512081217650), (12,1,5512081523335), (10,1,5512081524775), (9,1,5512081524850), (6,1,5512081540135), (5,1,5512081540210), (3,1,5512081540930)]

private theorem row6 (G : SimpleGraph (Fin 11)) (hc : G.Connected)
    (deleted : G.deleteIncidenceSet 10 = graphOfMask 11 17626680033279) (edges : G.edgeSet.ncard ≤ 23) :
    ∃ m ∈ ([9444734656926049394710,158495020111019088292975255562] : List ℕ),
      ∃ e : Fin 11 ↪ Fin 11, ∀ i j, G.Adj i j →
        m.testBit ((min (e i) (e j)).val*11+(max (e i) (e j)).val)=false :=
  eleven_from_row_cover 17626680033279 5 rows6 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) G hc deleted edges

private def rows7 : List Row11 := [(608,1,289677154405), (592,1,289686001765), (584,1,289686493285), (580,1,289686520165), (578,1,289686521365), (577,1,289686521425), (48,1,5512074799495), (40,1,5512075291015), (36,1,5512075317895), (34,1,5512075319335), (33,1,5512075319410), (24,1,5512081189255), (20,1,5512081216135), (18,1,5512081217575), (17,1,5512081217650), (12,1,5512081523335), (10,1,5512081524775), (9,1,5512081524850), (6,1,5512081540135), (5,1,5512081540210), (3,1,5512081540930)]

private theorem row7 (G : SimpleGraph (Fin 11)) (hc : G.Connected)
    (deleted : G.deleteIncidenceSet 10 = graphOfMask 11 8830587011071) (edges : G.edgeSet.ncard ≤ 23) :
    ∃ m ∈ ([9444734656926049394710,158495020111019088292975255562] : List ℕ),
      ∃ e : Fin 11 ↪ Fin 11, ∀ i j, G.Adj i j →
        m.testBit ((min (e i) (e j)).val*11+(max (e i) (e j)).val)=false :=
  eleven_from_row_cover 8830587011071 5 rows7 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) G hc deleted edges

private def rows8 : List Row11 := [(960,0,960), (288,1,8251746456835), (272,1,8251750388995), (264,1,8251750573315), (260,1,8251750569475), (258,1,8251750568035), (1,1,9282542719075), (608,1,289677154405), (592,1,289686001765), (584,1,289686493285), (580,1,289686520165), (578,1,289686521365), (48,1,5512074799495), (40,1,5512075291015), (36,1,5512075317895), (34,1,5512075319335), (24,1,5512081189255), (20,1,5512081216135), (18,1,5512081217575), (12,1,5512081523335), (10,1,5512081524775), (6,1,5512081540135)]

private theorem row8 (G : SimpleGraph (Fin 11)) (hc : G.Connected)
    (deleted : G.deleteIncidenceSet 10 = graphOfMask 11 34493988863) (edges : G.edgeSet.ncard ≤ 23) :
    ∃ m ∈ ([9444734656926049394710,158495020111019088292975255562] : List ℕ),
      ∃ e : Fin 11 ↪ Fin 11, ∀ i j, G.Adj i j →
        m.testBit ((min (e i) (e j)).val*11+(max (e i) (e j)).val)=false :=
  eleven_from_row_cover 34493988863 6 rows8 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) G hc deleted edges

private def rows9 : List Row11 := [(960,0,960), (288,1,8251746456835), (272,1,8251750388995), (264,1,8251750573315), (260,1,8251750569475), (258,1,8251750568035), (1,1,9213823242355), (224,1,495030278245), (208,1,495039125605), (200,1,495039617125), (196,1,495039644005), (194,1,495039645205), (48,1,5512074799495), (40,1,5512075291015), (36,1,5512075317895), (34,1,5512075319335), (24,1,5512081189255), (20,1,5512081216135), (18,1,5512081217575), (12,1,5512081523335), (10,1,5512081524775), (6,1,5512081540135)]

private theorem row9 (G : SimpleGraph (Fin 11)) (hc : G.Connected)
    (deleted : G.deleteIncidenceSet 10 = graphOfMask 11 17592320294911) (edges : G.edgeSet.ncard ≤ 23) :
    ∃ m ∈ ([9444734656926049394710,158495020111019088292975255562] : List ℕ),
      ∃ e : Fin 11 ↪ Fin 11, ∀ i j, G.Adj i j →
        m.testBit ((min (e i) (e j)).val*11+(max (e i) (e j)).val)=false :=
  eleven_from_row_cover 17592320294911 6 rows9 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) G hc deleted edges

private def rows10 : List Row11 := [(768,0,768), (704,0,704), (32,1,9282535462150), (16,1,9282542343430), (8,1,9282542712070), (4,1,9282542719750), (2,1,9282542719030), (1,1,9282542719075), (448,0,448)]

private theorem row10 (G : SimpleGraph (Fin 11)) (hc : G.Connected)
    (deleted : G.deleteIncidenceSet 10 = graphOfMask 11 134250495) (edges : G.edgeSet.ncard ≤ 23) :
    ∃ m ∈ ([9444734656926049394710,158495020111019088292975255562] : List ℕ),
      ∃ e : Fin 11 ↪ Fin 11, ∀ i j, G.Adj i j →
        m.testBit ((min (e i) (e j)).val*11+(max (e i) (e j)).val)=false :=
  eleven_from_row_cover 134250495 7 rows10 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) G hc deleted edges

private def rows11 : List Row11 := [(768,0,768), (640,0,640), (576,0,576), (32,1,9282535462150), (16,1,9282542343430), (8,1,9282542712070), (4,1,9282542719750), (2,1,9282542719030), (1,1,9282542719075), (384,0,384), (320,0,320), (192,0,192)]

private theorem row11 (G : SimpleGraph (Fin 11)) (hc : G.Connected)
    (deleted : G.deleteIncidenceSet 10 = graphOfMask 11 32767) (edges : G.edgeSet.ncard ≤ 23) :
    ∃ m ∈ ([9444734656926049394710,158495020111019088292975255562] : List ℕ),
      ∃ e : Fin 11 ↪ Fin 11, ∀ i j, G.Adj i j →
        m.testBit ((min (e i) (e j)).val*11+(max (e i) (e j)).val)=false :=
  eleven_from_row_cover 32767 8 rows11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) G hc deleted edges

private def rows12 : List Row11 := [(992,0,992), (464,1,1473230580100), (456,1,1473231071620), (452,1,1473231098500), (450,1,1473231099940), (449,1,1473231099970), (688,1,1602126784900), (680,1,1602127276420), (676,1,1602127303300), (674,1,1602127304740), (673,1,1602127304770), (280,1,692935993735), (276,1,692936020615), (274,1,692936022055), (273,1,692936022130), (268,1,692936327815), (266,1,692936329255), (265,1,692936329330), (262,1,692936344615), (261,1,692936344690), (259,1,692936345410), (368,1,1513291426180), (360,1,1513291917700), (356,1,1513291944580), (354,1,1513291946020), (353,1,1513291946050), (88,1,250473621895), (84,1,250473648775), (82,1,250473650215), (81,1,250473650290), (76,1,250473955975), (74,1,250473957415), (73,1,250473957490), (70,1,250473972775), (69,1,250473972850), (67,1,250473973570), (524,1,113068556935), (522,1,113068558375), (521,1,113068558450), (518,1,113068573735), (517,1,113068573810), (515,1,113068574530), (44,1,701524165255), (42,1,701524166695), (41,1,701524166770), (38,1,701524182055), (37,1,701524182130), (35,1,701524182850), (2,2,10247867097985), (4,2,10247867099185)]

private theorem row12 (G : SimpleGraph (Fin 11)) (hc : G.Connected)
    (deleted : G.deleteIncidenceSet 10 = graphOfMask 11 28639044305919) (edges : G.edgeSet.ncard ≤ 23) :
    ∃ m ∈ ([9444734656926049394710,158495020111019088292975255562] : List ℕ),
      ∃ e : Fin 11 ↪ Fin 11, ∀ i j, G.Adj i j →
        m.testBit ((min (e i) (e j)).val*11+(max (e i) (e j)).val)=false :=
  eleven_from_row_cover 28639044305919 5 rows12 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) G hc deleted edges

private def rows13 : List Row11 := [(96,1,5910750013825), (80,1,5910754929025), (392,1,498814490245), (388,1,498814509445), (386,1,498814511125), (65,1,5910754863490), (16,1,9101740578385), (385,1,498929473105), (12,1,5524161118840), (10,1,5524161120040), (6,1,5524161131560), (41,1,6941647653250), (37,1,6941647672450), (35,1,6941647673410)]

private theorem row13 (G : SimpleGraph (Fin 11)) (hc : G.Connected)
    (deleted : G.deleteIncidenceSet 10 = graphOfMask 11 26422640425919) (edges : G.edgeSet.ncard ≤ 23) :
    ∃ m ∈ ([9444734656926049394710,158495020111019088292975255562] : List ℕ),
      ∃ e : Fin 11 ↪ Fin 11, ∀ i j, G.Adj i j →
        m.testBit ((min (e i) (e j)).val*11+(max (e i) (e j)).val)=false :=
  eleven_from_row_cover 26422640425919 5 rows13 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) G hc deleted edges

private def rows14 : List Row11 := [(608,1,6872257694035), (208,1,6611072948245), (328,1,6615099603025), (580,1,6872260773715), (130,1,7985998895125), (257,1,7998079043665), (144,1,7985998960645), (264,1,7998079047760), (896,1,279836251030), (832,1,281096509750), (16,1,9077189204230), (2,1,9077189007670), (704,1,305255516515), (8,1,9101348518240), (1,1,9101348505955), (324,1,6683818825480)]

private theorem row14 (G : SimpleGraph (Fin 11)) (hc : G.Connected)
    (deleted : G.deleteIncidenceSet 10 = graphOfMask 11 2454876023) (edges : G.edgeSet.ncard ≤ 23) :
    ∃ m ∈ ([9444734656926049394710,158495020111019088292975255562] : List ℕ),
      ∃ e : Fin 11 ↪ Fin 11, ∀ i j, G.Adj i j →
        m.testBit ((min (e i) (e j)).val*11+(max (e i) (e j)).val)=false :=
  eleven_from_row_cover 2454876023 5 rows14 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) G hc deleted edges

private def rows15 : List Row11 := [(576,1,5785633919080), (528,1,8121877632040), (640,1,5785985783320), (516,1,8121827496280), (514,1,5785700570920), (808,2,3605996767825), (80,1,8053174932520), (320,1,5721209409640), (144,1,7711171384360), (396,1,1512728719945), (258,1,5721276061480), (384,1,5721561273880), (272,1,7928604103720), (260,1,7928553967960), (204,1,1469695160905), (194,1,426303133480), (192,1,5915288309815), (6,1,5991590630440), (132,1,7711121248600), (130,1,5915304564775), (68,1,5922804438040), (66,1,7984992261400), (20,1,5922787463800), (18,1,5922787465000)]

private theorem row15 (G : SimpleGraph (Fin 11)) (hc : G.Connected)
    (deleted : G.deleteIncidenceSet 10 = graphOfMask 11 87874423) (edges : G.edgeSet.ncard ≤ 23) :
    ∃ m ∈ ([9444734656926049394710,158495020111019088292975255562] : List ℕ),
      ∃ e : Fin 11 ↪ Fin 11, ∀ i j, G.Adj i j →
        m.testBit ((min (e i) (e j)).val*11+(max (e i) (e j)).val)=false :=
  eleven_from_row_cover 87874423 5 rows15 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) G hc deleted edges

private def rows16 : List Row11 := [(960,1,4754640441730), (640,1,8122146263170), (576,1,8123152896130), (528,1,8123203031170), (768,2,6971279512705), (516,1,8123202965890), (8,2,10396561997905), (513,1,5787059523970), (192,1,8054701854850), (144,1,8054751989890), (132,1,8054751924610), (384,1,7928872734850), (80,1,8054248673410), (68,1,8054248608130), (320,1,7929879367810), (20,1,8054148338050), (272,1,7929929502850), (260,1,7929929437570), (257,1,5722635014530), (129,1,5923961606530), (65,1,5924716581250), (17,1,5924649734530), (5,1,5924649538690)]

private theorem row16 (G : SimpleGraph (Fin 11)) (hc : G.Connected)
    (deleted : G.deleteIncidenceSet 10 = graphOfMask 11 10826897069) (edges : G.edgeSet.ncard ≤ 23) :
    ∃ m ∈ ([9444734656926049394710,158495020111019088292975255562] : List ℕ),
      ∃ e : Fin 11 ↪ Fin 11, ∀ i j, G.Adj i j →
        m.testBit ((min (e i) (e j)).val*11+(max (e i) (e j)).val)=false :=
  eleven_from_row_cover 10826897069 6 rows16 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) G hc deleted edges

private def rows17 : List Row11 := [(960,1,4754640441730), (640,1,8122146263170), (576,1,8123152896130), (528,1,8123203031170), (768,2,6971279512705), (516,1,8123202965890), (2,2,10203287412865), (513,1,5787059523970), (192,1,8054701854850), (144,1,8054751989890), (384,1,7928872734850), (80,1,8054248673410), (320,1,7929879367810), (272,1,7929929502850), (260,1,7929929437570), (257,1,5722635014530), (132,1,8054685077890), (129,1,5923961606530), (68,1,8053175128450), (65,1,5924716581250), (20,1,8053141705090), (17,1,5924649734530), (5,1,5924649538690)]

private theorem row17 (G : SimpleGraph (Fin 11)) (hc : G.Connected)
    (deleted : G.deleteIncidenceSet 10 = graphOfMask 11 558435227309) (edges : G.edgeSet.ncard ≤ 23) :
    ∃ m ∈ ([9444734656926049394710,158495020111019088292975255562] : List ℕ),
      ∃ e : Fin 11 ↪ Fin 11, ∀ i j, G.Adj i j →
        m.testBit ((min (e i) (e j)).val*11+(max (e i) (e j)).val)=false :=
  eleven_from_row_cover 558435227309 6 rows17 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) G hc deleted edges

/-- Every connected extension of one of the eighteen final ten-vertex parents,
with any choice of up to 23 total edges, has an official sparse placement. -/
theorem eleven_from_last_parents (G : SimpleGraph (Fin 11)) (hc : G.Connected)
    (h : ∃ p ∈ parents11, G.deleteIncidenceSet 10 = graphOfMask 11 p)
    (edges : G.edgeSet.ncard ≤ 23) :
    ∃ m ∈ ([9444734656926049394710,158495020111019088292975255562] : List ℕ),
      ∃ e : Fin 11 ↪ Fin 11, ∀ i j, G.Adj i j →
        m.testBit ((min (e i) (e j)).val*11+(max (e i) (e j)).val)=false := by
  obtain ⟨p,hp,deleted⟩ := h
  simp only [parents11,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row0 G hc deleted edges
  · exact row1 G hc deleted edges
  · exact row2 G hc deleted edges
  · exact row3 G hc deleted edges
  · exact row4 G hc deleted edges
  · exact row5 G hc deleted edges
  · exact row6 G hc deleted edges
  · exact row7 G hc deleted edges
  · exact row8 G hc deleted edges
  · exact row9 G hc deleted edges
  · exact row10 G hc deleted edges
  · exact row11 G hc deleted edges
  · exact row12 G hc deleted edges
  · exact row13 G hc deleted edges
  · exact row14 G hc deleted edges
  · exact row15 G hc deleted edges
  · exact row16 G hc deleted edges
  · exact row17 G hc deleted edges

end SparsePlacement

/- The final placement statements are invariant under initial vertex labels. -/

namespace SparsePlacement
open SimpleGraph

theorem eleven_after_relabel (G : SimpleGraph (Fin 11)) (hc : G.Connected)
    (h : ∃ (a : Fin 11 ≃ Fin 11) (p : ℕ), p ∈ parents11 ∧
      (G.comap a).deleteIncidenceSet 10 = graphOfMask 11 p)
    (edges : G.edgeSet.ncard ≤ 23) :
    ∃ m ∈ ([9444734656926049394710,158495020111019088292975255562] : List ℕ),
      ∃ e : Fin 11 ↪ Fin 11, ∀ i j, G.Adj i j →
        m.testBit ((min (e i) (e j)).val*11+(max (e i) (e j)).val)=false := by
  classical
  obtain ⟨a,p,mem,deleted⟩ := h
  let f := SimpleGraph.Iso.comap a G
  have cnt : (G.comap a).edgeSet.ncard = G.edgeSet.ncard := by
    simpa only [SimpleGraph.edgeFinset_card,Set.fintypeCard_eq_ncard] using f.card_edgeFinset_eq
  obtain ⟨m,hm,e,placed⟩ := eleven_from_last_parents _ (f.symm.connected_iff.mp hc)
    ⟨p,mem,deleted⟩ (cnt ▸ edges)
  refine ⟨m,hm,a.symm.toEmbedding.trans e,fun i j edge => placed _ _ ?_⟩
  change G.Adj (a (a.symm i)) (a (a.symm j))
  simpa only [Equiv.apply_symm_apply] using edge

theorem twelve_after_relabel (G : SimpleGraph (Fin 12))
    (h : ∃ a : Fin 12 ≃ Fin 12, ∀ i j : Fin 12, i<11 → j<11 →
      (G.Adj (a i) (a j) ↔ (graphOfMask 12 20565442790836781).Adj i j))
    (edges : G.edgeSet.ncard ≤ 23) :
    ∃ e : Fin 12 ↪ Fin 12, ∀ i j, G.Adj i j →
      (40564825856395375891792278241302 : ℕ).testBit
        ((min (e i) (e j)).val*12+(max (e i) (e j)).val)=false := by
  classical
  obtain ⟨a,parent⟩ := h
  have cnt : (G.comap a).edgeSet.ncard = G.edgeSet.ncard := by
    simpa only [SimpleGraph.edgeFinset_card,Set.fintypeCard_eq_ncard] using
      (SimpleGraph.Iso.comap a G).card_edgeFinset_eq
  obtain ⟨e,placed⟩ := twelve_from_last_parent (G.comap a) parent (cnt ▸ edges)
  refine ⟨a.symm.toEmbedding.trans e,fun i j edge => placed _ _ ?_⟩
  change G.Adj (a (a.symm i)) (a (a.symm j))
  simpa only [Equiv.apply_symm_apply] using edge

end SparsePlacement

/- A simultaneous deletion ordering witnesses all sparse cutoff bounds. -/
namespace SparsePlacement
open SimpleGraph
open scoped Classical

/-- A chain indexed by the number of deletions remaining before order one. -/
def Peeling (cap : ℕ → ℕ) (q : ℕ) :
    (k : ℕ) → {V : Type} → [Fintype V] → SimpleGraph V → ℕ → Prop
  | 0, _, _, G, r =>
      G.edgeSet.ncard ≤ cap 0 ∧ ∀ u, G.edgeSet.ncard + r*G.degree u ≤ q
  | k+1, V, _, G, r =>
      G.edgeSet.ncard ≤ cap (k+1) ∧
      (∀ u, G.edgeSet.ncard + r*G.degree u ≤ q) ∧
      ∃ v : V, (∀ u, G.degree u ≤ G.degree v) ∧
        Peeling cap q k (G.induce ({v}ᶜ : Set V)) (r+1)

theorem peeling_of_cutoffs (cap : ℕ → ℕ) {q : ℕ} (k : ℕ)
    (arith : ∀ i < k, ∀ e d : ℕ, e ≤ cap (i+1) → 2*e ≤ (i+2)*d → e-d ≤ cap i)
    {V : Type} [Fintype V] (G : SimpleGraph V) (r : ℕ)
    (size : Fintype.card V = k+1) (few : G.edgeSet.ncard ≤ cap k)
    (budget : ∀ u, G.edgeSet.ncard + r*G.degree u ≤ q) :
    Peeling cap q k G r := by
  classical
  induction k generalizing V r with
  | zero => exact ⟨few,budget⟩
  | succ k ih =>
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v,hm,lower,viable⟩ := deletion_step G size few (arith k (Nat.lt_succ_self k)) budget
    refine ⟨few,budget,v,hm,ih (fun i hi => arith i (Nat.lt_succ_of_lt hi)) _ _ ?_ lower viable⟩
    rw [Fintype.card_compl_set, size]
    simp

def caps11 (k : ℕ) : ℕ := if h : k<11 then smallCaps11 ⟨k,h⟩ else 0
def caps12 (k : ℕ) : ℕ := if h : k<12 then smallCaps12 ⟨k,h⟩ else 0

theorem eleven_peeling (G : SimpleGraph (Fin 11)) (few : G.edgeSet.ncard ≤ 23) :
    Peeling caps11 23 10 G 0 := by
  refine peeling_of_cutoffs caps11 10 ?_ G 0 (by decide) few (fun _ => by simpa using few)
  intro i hi e d
  simpa [caps11,Nat.lt_trans hi (by decide : 10<11),show i+1<11 by omega]
    using successive_eleven (⟨i,hi⟩ : Fin 10) e d

theorem twelve_peeling (G : SimpleGraph (Fin 12)) (few : G.edgeSet.ncard ≤ 23) :
    Peeling caps12 23 11 G 0 := by
  refine peeling_of_cutoffs caps12 11 ?_ G 0 (by decide) few (fun _ => by simpa using few)
  intro i hi e d
  simpa [caps12,Nat.lt_trans hi (by decide : 11<12),show i+1<12 by omega]
    using successive_twelve (⟨i,hi⟩ : Fin 11) e d

end SparsePlacement

#print axioms SparsePlacement.viable_deletion
#print axioms SparsePlacement.deletion_step
#print axioms SparsePlacement.successive_eleven
#print axioms SparsePlacement.successive_twelve
#print axioms SparsePlacement.twelve_from_last_parent
#print axioms SparsePlacement.eleven_from_row_cover
#print axioms SparsePlacement.eleven_from_last_parents
#print axioms SparsePlacement.eleven_after_relabel
#print axioms SparsePlacement.twelve_after_relabel
#print axioms SparsePlacement.eleven_peeling
#print axioms SparsePlacement.twelve_peeling
