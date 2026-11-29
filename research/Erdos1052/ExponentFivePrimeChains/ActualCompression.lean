import CountLedger
import ForestCount
import ForkInputs
import WidthThree

/-! A global binary budget for non-Mersenne mixed shifts, using the length-five
obstruction for constant width three and the arity balance of the support forest. -/
namespace FiveCount
open Finset FixedCore.ParityLedger
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private theorem donor_budget {a:ℕ} {S:Finset ℕ} (ha : 0<a)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*243) (bal : FixedCore.Balanced 243 a S) :
    (S.filter (fun p=>3∣p+1)).card + (2^a+1).factorization 3 ≤ 5 := by
  have tot := shift_capacity ha (by decide : Odd 243) bal pr (by decide : 3≠2)
  have e5 : (243:ℕ).factorization 3=5 := by
    change (3^5:ℕ).factorization 3=5
    rw [Nat.prime_three.factorization_pow,Finsupp.single_eq_same]
  rw [if_pos (by decide : 3∣243),e5] at tot
  dsimp only [rootUse] at tot
  have pt (p : ℕ) (_:p∈S) : (if 3∣p+1 then 1 else 0 : ℕ) ≤ (1+p).factorization 3 := by
    by_cases d : 3∣p+1
    · rw [if_pos d]
      exact Nat.prime_three.factorization_pos_of_dvd (by omega) (by simpa [Nat.add_comm] using d)
    · simp [d]
  have b := sum_le_sum pt
  simp only [sum_boole,Nat.cast_id] at b
  omega

theorem actual_sixteen {n:ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (u : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (five : n.factorization 3=5) :
    16*((n.primeFactors.erase 3).filter counted).card+34*((2^(padicValNat 2 n)+1).factorization 3)
      ≤5*(padicValNat 2 n)+151 := by
  let S := support n
  let a := n.factorization 2
  obtain ⟨ha,pr,bal,e⟩ := data unit u five
  have prS (p) (hp:p∈S) : p.Prime ∧ p≠2 :=
    ⟨(pr p hp).1,ne_of_mem_erase (mem_filter.mp hp).1⟩
  have no3 : 3∉S := fun h=>(mem_filter.mp h).2 (by simp)
  have eq : (2^a+1)*244*(∏p∈S,(p+1))=2^(a+1)*243*(∏p∈S,p) := by
    simpa only [Nat.add_comm 1] using e
  obtain ⟨cl,_,uniq,_,_,sq,_,_⟩ := facts (N:=({3}:Finset ℕ)) prS
    (fun q pq d => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_three).mp
      (pq.dvd_of_dvd_pow (show q∣3^5 from d)))) eq
  have close (r) (rp:r.Prime) (r2:r≠2) (r3:r≠3) := cl r rp r2 (by simpa using r3)
  have square (r) (rp:r.Prime) (r2:r≠2) (r3:r≠3) := sq r rp r2 (by simpa using r3)
  have own (r) (hr:r∈S) := uniq r (prS r hr).1 (prS r hr).2
    (by intro h;exact no3 ((mem_singleton.mp h) ▸ hr))
  have pos (p) (mem:p∈S) : 1≤width p := by
    apply Nat.prime_two.factorization_pos_of_dvd (by omega : 1+p≠0)
    obtain ⟨k,h⟩ := (prS p mem).1.odd_of_ne_two (prS p mem).2
    exact ⟨k+1,by omega⟩
  have packed := weight_compression S pos own
    (fun p m=>width_three_fork close square m) (fun p m=>clean_leaf prS no3 close m)
    (WidthThree.width_three_count S fun p m=>(prS p m).1) (forced_pair pr bal).2
  have even := even_budget ha pr bal
  have donor := donor_budget ha pr bal
  have bin := binary_sum ha pr e
  rw [←counted_support_eq,←Nat.factorization_def n Nat.prime_two]
  change 16*(S.filter counted).card+34*(2^a+1).factorization 3≤5*a+151
  change (S.filter (fun p=>Even (width p))).card + 2*(2^a+1).factorization 3≤10 at even
  change (S.filter (fun p=>3∣p+1)).card+(2^a+1).factorization 3≤5 at donor
  change 2+(∑p∈S,width p)=a+1 at bin
  omega

#print axioms actual_sixteen
end FiveCount
