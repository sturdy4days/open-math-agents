import KernelLedger
import ForestCancellation
import PriceEdges

/-! Apply the injective successor argument of Graham to the ordinary primes
in the kernel with distinguished components 2, 3 and 5. -/
namespace CoreTwoFive
open Finset SevenForce

def successor (p : ℕ) := (p+1).primeFactors.sup id
def branching (S : Finset ℕ) := S.filter (fun p => 5<successor p)
def terminals (S : Finset ℕ) := S \ branching S
def cost (p : ℕ) := gain p*price p

theorem cost_one {p : ℕ} (big : 5<p) : 1≤cost p := by
  have pp : (0:ℚ)<p := by exact_mod_cast (show 0<p by omega)
  apply one_le_mul_of_one_le_of_one_le _ (price_one p (by omega))
  exact (le_div_iff₀ pp).mpr (by linarith)
theorem gain_pos {p : ℕ} (big : 5<p) : 0<gain p := by
  have pp : (0:ℚ)<p := by exact_mod_cast (show 0<p by omega)
  unfold gain; positivity

theorem successor_mem {p : ℕ} (gt : 5 < successor p) : successor p ∈ (p+1).primeFactors := by
  have ne : (p+1).primeFactors.Nonempty := by
    by_contra! empty
    simp [successor, empty] at gt
  simpa [successor] using (sup_mem_of_nonempty (f := id) ne)
theorem le_successor {p q : ℕ} (m : q∈(p+1).primeFactors) : q ≤ successor p :=
  Finset.le_sup (f:=id) m

theorem odd_two_succ {p : ℕ} (prime : p.Prime) (big : 5<p) : 2 ∣ p+1 := by
  obtain ⟨k,eq⟩ := prime.odd_of_ne_two (by omega)
  exact ⟨k+1,by omega⟩

theorem forced_seed {a f q : ℕ} {S : Finset ℕ} (h : Kernel a f S) (hq : q.Prime) (big : 5<q)
    (dv : q ∣ 2^a+1) : q∈S := by
  have v : 0<val q (2^a+1) := hq.factorization_pos_of_dvd (by positivity) dv
  by_contra no
  have e := ledger_ordinary h big
  rw [if_neg no] at e
  omega

theorem forced_successor {a f p q : ℕ} {S : Finset ℕ} (h : Kernel a f S) (m : p∈S)
    (hq : q.Prime) (big : 5<q) (dv : q ∣ p+1) : q∈S := by
  have v : 0<val q (p+1) := hq.factorization_pos_of_dvd (by omega) dv
  have v' := spend_member (q:=q) m
  by_contra no
  have e := ledger_ordinary h big
  rw [if_neg no] at e
  omega

theorem forest_bound {a f : ℕ} {S : Finset ℕ} (h : Kernel a f S) :
    ∏p∈S,gain p ≤ ∏p∈terminals S,cost p := by
  classical
  have sub : branching S ⊆ S := filter_subset ..
  have gt {p} (m : p∈branching S) : 5<successor p := (mem_filter.mp m).2
  have dv {p} (m : p∈branching S) := Nat.dvd_of_mem_primeFactors (successor_mem (gt m))
  have pr {p} (m : p∈branching S) := Nat.prime_of_mem_primeFactors (successor_mem (gt m))
  have into : ∀p∈branching S,successor p ∈ S := fun _ m =>
    forced_successor h (sub m) (pr m) (gt m) (dv m)
  have inj : Set.InjOn successor (branching S : Set ℕ) := by
    intro p mp r mr eq
    by_contra ne
    let q := successor p
    have vp : 0<val q (p+1) := (pr mp).factorization_pos_of_dvd (by omega) (dv mp)
    have vr : 0<val q (r+1) := (pr mp).factorization_pos_of_dvd (by omega) (eq.symm ▸ dv mr)
    have s : ({p,r} : Finset ℕ) ⊆ S := by
      intro z hz; simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl; exact sub mp; exact sub mr
    have c := spend_mono (q:=q) s
    simp [spend,ne] at c
    have e := ledger_ordinary h (gt mp)
    change _ + spend q S = _ at e
    rw [if_pos (into p mp)] at e
    change val q (p+1)+val q (r+1) ≤ spend q S at c
    omega
  apply UnitaryForest.cancel_potential sub successor into inj gain cost
  · exact fun _ m => (gain_pos (h.ordinary _ m).2).le
  · exact fun _ m => zero_lt_one.trans_le (cost_one (h.ordinary _ m).2)
  · intro p m; exact le_mul_of_one_le_right (gain_pos (h.ordinary _ m).2).le (price_one _ (by have := (h.ordinary p m).2; omega))
  · intro p m
    have big := (h.ordinary _ (sub m)).2
    have qbig := gt m
    have cop := (Nat.coprime_primes Nat.prime_two (pr m)).mpr (by omega)
    have edge := price_edge (h.ordinary _ (sub m)).1 (by omega) (by omega : 3<successor p)
      (cop.mul_dvd_of_dvd_of_dvd (odd_two_succ (h.ordinary _ (sub m)).1 big) (dv m))
    exact mul_le_mul_of_nonneg_left edge (gain_pos (h.ordinary _ (into _ m)).2).le

end CoreTwoFive
