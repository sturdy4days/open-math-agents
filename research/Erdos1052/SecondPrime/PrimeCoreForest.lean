import PrimeCoreLedger
import KernelForest
namespace PrimeCore
open Finset CoreTwoFive SevenForce

def child (q p : ℕ) := ((p+1).primeFactors.erase q).sup id
def branching (q : ℕ) (S : Finset ℕ) := S.filter (fun p=>5<child q p)
def terminals (q : ℕ) (S : Finset ℕ) := S \ branching q S

theorem child_active {q p : ℕ} (gt : 5<child q p) : child q p ∈ (p+1).primeFactors.erase q := by
  have ne : ((p+1).primeFactors.erase q).Nonempty := by
    by_contra! empty
    simp [child,empty] at gt
  simpa only [child,Set.image_id,Finset.mem_coe] using (sup_mem_of_nonempty (f:=id) ne)
theorem child_mem {q p : ℕ} (gt : 5<child q p) : child q p ∈ (p+1).primeFactors :=
  mem_of_mem_erase (child_active gt)
theorem child_ne {q p : ℕ} (gt : 5<child q p) : child q p≠q := ne_of_mem_erase (child_active gt)
theorem le_child {q l p : ℕ} (m : l∈(p+1).primeFactors) (ne : l≠q) : l≤child q p :=
  le_sup (f:=id) (mem_erase.mpr ⟨ne,m⟩)
theorem forced_successor {a q f p l : ℕ} {S : Finset ℕ} (h : Kernel a q f S) (m : p∈S)
    (pr : l.Prime) (big : 5<l) (ne : l≠q) (dv : l∣p+1) : l∈S := by
  have v : 0<val l (p+1) := pr.factorization_pos_of_dvd (by omega) dv
  have v' := spend_member (q:=l) m
  by_contra no
  have e := ledger_ordinary h big ne
  rw [if_neg no] at e
  omega

theorem forest_bound {a q f : ℕ} {S : Finset ℕ} (h : Kernel a q f S) :
    ∏p∈S,gain p ≤ ∏p∈terminals q S,cost p := by
  classical
  have sub : branching q S ⊆ S := filter_subset ..
  have gt {p} (m : p∈branching q S) : 5<child q p := (mem_filter.mp m).2
  have dv {p} (m : p∈branching q S) := Nat.dvd_of_mem_primeFactors (child_mem (gt m))
  have pr {p} (m : p∈branching q S) := Nat.prime_of_mem_primeFactors (child_mem (gt m))
  have into : ∀p∈branching q S,child q p ∈ S := fun _ m =>
    forced_successor h (sub m) (pr m) (gt m) (child_ne (gt m)) (dv m)
  have inj : Set.InjOn (child q) (branching q S : Set ℕ) := by
    intro p mp r mr eq
    by_contra ne
    let ell := child q p
    have vp : 0<val ell (p+1) := (pr mp).factorization_pos_of_dvd (by omega) (dv mp)
    have vr : 0<val ell (r+1) := (pr mp).factorization_pos_of_dvd (by omega) (eq.symm ▸ dv mr)
    have s : ({p,r} : Finset ℕ) ⊆ S := by
      intro z hz; simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl; exact sub mp; exact sub mr
    have c := spend_mono (q:=ell) s
    simp [spend,ne] at c
    have e := ledger_ordinary h (gt mp) (child_ne (gt mp))
    change _ + spend ell S = _ at e
    rw [if_pos (into p mp)] at e
    change val ell (p+1)+val ell (r+1) ≤ spend ell S at c
    omega
  apply UnitaryForest.cancel_potential sub (child q) into inj gain cost
  · exact fun _ m => (gain_pos (h.ordinary _ m).2.1).le
  · exact fun _ m => zero_lt_one.trans_le (cost_one (h.ordinary _ m).2.1)
  · intro p m; exact le_mul_of_one_le_right (gain_pos (h.ordinary _ m).2.1).le (price_one _ (by have := (h.ordinary p m).2.1; omega))
  · intro p m
    have big := (h.ordinary _ (sub m)).2.1
    have qbig := gt m
    have cop := (Nat.coprime_primes Nat.prime_two (pr m)).mpr (by omega)
    have edge := price_edge (h.ordinary _ (sub m)).1 (by omega) (by omega : 3<child q p)
      (cop.mul_dvd_of_dvd_of_dvd (odd_two_succ (h.ordinary _ (sub m)).1 big) (dv m))
    exact mul_le_mul_of_nonneg_left edge (gain_pos (h.ordinary _ (into _ m)).2.1).le

end PrimeCore
