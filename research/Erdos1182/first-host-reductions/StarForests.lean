import TenClique21
import StarTable

/-! A graph with an induced twelve-vertex star forest forces the first target on twenty-one vertices. -/
namespace FirstBipartite.Star
open Finset SimpleGraph

/-- Enumerate nondecreasing positive parts by choosing their first entry. -/
def partitions : Nat → Nat → Nat → List (List Nat)
  | 0,n,_ => if n=0 then [[]] else []
  | fuel+1,n,lo => if n=0 then [[]] else
    (List.range (n+1)).flatMap fun a =>
      if lo ≤ a then (partitions fuel (n-a) a).map (a::·) else []

private theorem partition_mem (p : List Nat) (fuel n lo : Nat)
    (sorted : p.Pairwise (· ≤ ·)) (positive : ∀ a ∈ p, lo ≤ a) (loPos : 0 < lo)
    (len : p.length ≤ fuel) (sum : p.sum = n) : p ∈ partitions fuel n lo := by
  induction p generalizing fuel n lo with
  | nil =>
    have hn : n=0 := by simpa using sum.symm
    subst n
    cases fuel <;> simp [partitions]
  | cons a p ih =>
    obtain ⟨aPos,tail⟩ := List.pairwise_cons.mp sorted
    have hla := positive a (by simp)
    have hsum : a+p.sum=n := by simpa using sum
    have nonzero : n≠0 := by omega
    cases fuel with
    | zero => simp at len
    | succ fuel =>
      have hlen : p.length ≤ fuel := by simpa using len
      simp only [partitions,if_neg nonzero,List.mem_flatMap,List.mem_range]
      refine ⟨a,by omega,?_⟩
      rw [if_pos hla]
      exact List.mem_map.mpr ⟨p,ih fuel (n-a) a tail aPos (by omega) hlen (by omega),rfl⟩

private theorem length_le_total (p : List Nat) (h : ∀ a ∈ p, 1 ≤ a) : p.length ≤ p.sum := by
  induction p with
  | nil => simp
  | cons a p ih =>
    have ha := h a (by simp)
    have hp := ih (fun i hi => h i (by simp [hi]))
    simp only [List.length_cons,List.sum_cons]
    omega

/-- In each consecutive block, vertex zero within the block is its star center. -/
def starEdge : List Nat → Nat → Nat → Bool
  | [],_,_ => false
  | n::ns,i,j => if i < n ∧ j < n then (i != j) && (i == 0 || j == 0)
    else if n ≤ i ∧ n ≤ j then starEdge ns (i-n) (j-n) else false

private def vertex (w i : Nat) : Fin 12 :=
  ⟨(((w/2) >>> (4*i)) % 16) % 12, Nat.mod_lt _ (by decide)⟩

private def valid (p : List Nat) (w : Nat) : Prop :=
  if w%2=0 then
    (∀ i j : Fin 11, vertex w i.val = vertex w j.val → i=j) ∧
    ∀ i j : Fin 11, Target.Adj i j → starEdge p (vertex w i.val).val (vertex w j.val).val = false
  else
    (∀ i j : Fin 10, vertex w i.val = vertex w j.val → i=j) ∧
    ∀ i j : Fin 10, starEdge p (vertex w i.val).val (vertex w j.val).val = false

private instance (p : List Nat) (w : Nat) : Decidable (valid p w) := by unfold valid; infer_instance

set_option maxHeartbeats 0 in
private theorem table : (partitions 12 12 1).all (fun p => entries.any (fun row =>
    (p == row.1) && decide (valid row.1 row.2))) = true := by decide +kernel

/-- An induced star forest of any nondecreasing block sizes summing to twelve is excluded. -/
theorem forces {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (n : Fintype.card α = 21) (tri : G.CliqueFree 3)
    (p : List Nat) (sorted : p.Pairwise (· ≤ ·)) (pos : ∀ a ∈ p, 1 ≤ a) (sum : p.sum=12)
    (e : Fin 12 ↪ α) (red : ∀ i j, G.Adj (e i) (e j) ↔ starEdge p i.val j.val = true) : Target ⊑ Gᶜ := by
  have lp := length_le_total p pos
  have mem := partition_mem p 12 12 1 sorted pos (by decide) (by omega) sum
  obtain ⟨⟨q,w⟩,_,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp table p mem)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨rfl,ok⟩ := ok
  unfold valid at ok
  split at ok
  · let f (i : Fin 11) := e (vertex w i.val)
    have inj : Function.Injective f := fun a b h => ok.1 _ _ (e.injective h)
    let hom : Target →g Gᶜ := {toFun := f, map_rel' := fun {a b} h =>
      ⟨inj.ne h.ne,fun edge => Bool.noConfusion (((red _ _).mp edge).symm.trans (ok.2 a b h))⟩}
    exact ⟨hom.toCopy inj⟩
  · let f (i : Fin 10) := e (vertex w i.val)
    have inj : Function.Injective f := fun a b h => ok.1 _ _ (e.injective h)
    let S : Finset α := univ.image f
    have cS : S.card=10 := by simp [S,card_image_of_injective _ inj]
    apply TenClique.forced G n tri S cS
    intro x hx y hy edge
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact Bool.noConfusion (((red _ _).mp edge).symm.trans (ok.2 a b))
end FirstBipartite.Star
#print axioms FirstBipartite.Star.forces
