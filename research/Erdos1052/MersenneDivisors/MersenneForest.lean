import ForestBudget
import MersenneOwner
import CoreTerminalCost

/-! Exact Mersenne, impure-terminal, binary-root and fork-excess counts at exponent five. -/
namespace MersenneForest
open Finset MersenneOwner

def children (n p : ℕ) := (P n).filter (fun q=>q∣p+1)
def leaves (n : ℕ) := (P n).filter (fun p=>(children n p).card=0)
def E (n : ℕ) := ∑p∈P n, ((children n p).card-1)
def D (n : ℕ) :=
  ((P n).filter (fun p=>ordCompl[2] (p+1)≠1 ∧ ∀q∈P n, ¬q∣p+1)).card
def M (n : ℕ) := (n.primeFactors.filter (fun p=>ordCompl[2] (p+1)=1)).card

theorem children_zero {n p : ℕ} :
    (children n p).card=0 ↔ ∀q∈P n,¬q∣p+1 := by
  rw [card_eq_zero]
  constructor
  · intro eqn q qm dvd
    have mem : q∈children n p := mem_filter.mpr ⟨qm,dvd⟩
    simp [eqn] at mem
  · intro none
    apply eq_empty_iff_forall_notMem.mpr
    intro q mem
    exact none q (mem_filter.mp mem).1 (mem_filter.mp mem).2

private theorem pure_terminal {n p : ℕ} (pure : ordCompl[2] (p+1)=1) :
    (children n p).card=0 := by
  apply children_zero.mpr
  intro q mem dv
  obtain ⟨qn,q2,_⟩ := mem_P.mp mem
  have prime := Nat.prime_of_mem_primeFactors qn
  have power : p+1=2^((p+1).factorization 2) := by
    simpa [pure] using (Nat.ordProj_mul_ordCompl_eq_self (p+1) 2).symm
  rw [power] at dv
  exact q2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow dv))

private theorem leaf_split (n : ℕ) :
    (leaves n).card = ((P n).filter (fun p=>ordCompl[2] (p+1)=1)).card+D n := by
  classical
  let T := leaves n
  have pure : T.filter (fun p=>ordCompl[2] (p+1)=1) =
      (P n).filter (fun p=>ordCompl[2] (p+1)=1) := by
    ext p
    simp only [T,leaves,mem_filter]
    exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,pure_terminal h.2⟩,h.2⟩⟩
  have other : T.filter (fun p=>¬ordCompl[2] (p+1)=1) =
      (P n).filter (fun p=>ordCompl[2] (p+1)≠1 ∧ ∀q∈P n,¬q∣p+1) := by
    ext p
    simp only [T,leaves,mem_filter,children_zero]
    tauto
  have split := Finset.card_filter_add_card_filter_not (s:=T) (fun p=>ordCompl[2] (p+1)=1)
  rw [pure,other] at split
  exact split.symm

theorem mersenne_split {n : ℕ} (three : 3∈n.primeFactors) :
    M n = ((P n).filter (fun p=>ordCompl[2] (p+1)=1)).card+1 := by
  classical
  let U := (P n).filter (fun p=>ordCompl[2] (p+1)=1)
  have eqn : n.primeFactors.filter (fun p=>ordCompl[2] (p+1)=1) = insert 3 U := by
    ext p
    simp only [mem_filter,mem_insert,U,mem_P]
    constructor
    · rintro ⟨mem,pure⟩
      by_cases p3 : p=3
      · exact Or.inl p3
      · have p2 : p≠2 := by
          rintro rfl
          exact (by
            change ¬3/2^(3 : ℕ).factorization 2=1
            rw [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2∣3)]
            decide : ¬ordCompl[2] (2+1)=1) pure
        exact Or.inr ⟨⟨mem,p2,p3⟩,pure⟩
    · rintro (rfl|⟨⟨mem,_,_⟩,pure⟩)
      · refine ⟨three,?_⟩
        change 4/2^(2^2 : ℕ).factorization 2=1
        rw [Nat.factorization_pow_self Nat.prime_two]
        decide
      · exact ⟨mem,pure⟩
  have gone : 3∉U := fun h=>(mem_P.mp (mem_filter.mp h).1).2.2 rfl
  change _ = U.card+1
  unfold M
  rw [eqn,card_insert_of_notMem gone]

theorem exact_forest {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (sole : CorePath243.Sole n)
    (e : n.factorization 3=5) :
    M n+D n=(binaryRoots n).card+E n+2 := by
  classical
  have owned : ((P n) : Set ℕ).PairwiseDisjoint (children n) := by
    intro p hp r hr ne
    apply disjoint_left.mpr
    intro q qp qr
    obtain ⟨qm,dp⟩ := mem_filter.mp qp
    obtain ⟨_,dr⟩ := mem_filter.mp qr
    have v := mem_P.mp qm
    obtain ⟨_,_,unique⟩ := CorePath243.unique_seed hu sole (mem_P.mp hp).1
      (Nat.prime_of_mem_primeFactors v.1) v.2.1 v.2.2
      (by simpa [MersenneOwner.simple hu sole hp,Nat.add_comm] using dp)
    exact unique r (mem_P.mp hr).1 ne.symm (by simpa [MersenneOwner.simple hu sole hr,Nat.add_comm] using dr)
  have root : (P n).filter (fun q=>∀p∈P n,q∉children n p)=roots n := by
    ext q
    simp only [roots,children,mem_filter]
    tauto
  have exactCount := ForestBudget.exact_filter (P n) (children n) (fun _ _=>filter_subset ..) owned
  rw [root,roots_card hu sole e] at exactCount
  change (leaves n).card=(binaryRoots n).card+1+E n at exactCount
  have three := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,Nat.dvd_of_factorization_pos
    (by omega : n.factorization 3≠0),hu.2.ne'⟩
  have a := mersenne_split three
  have b := leaf_split n
  omega

theorem ternary_cost {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (sole : CorePath243.Sole n)
    (e : n.factorization 3=5) : D n+(2^(n.factorization 2)+1).factorization 3≤5 :=
  MersenneOwner.actual_oddpart_terminal_cost hu sole e

/-- The Mersenne count and the sum of the two independent sources differ by at most three
in the lower direction, and at most two in the upper direction. -/
theorem two_sided {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (sole : CorePath243.Sole n)
    (e : n.factorization 3=5) :
    M n≤(binaryRoots n).card+E n+2 ∧
      (binaryRoots n).card+E n+(2^(n.factorization 2)+1).factorization 3≤M n+3 := by
  have a := exact_forest hu sole e
  have b := ternary_cost hu sole e
  omega

#print axioms exact_forest
#print axioms ternary_cost
#print axioms two_sided
end MersenneForest
