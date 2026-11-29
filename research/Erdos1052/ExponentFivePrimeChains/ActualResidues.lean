import CountLedger
import ThreeResidues

/-! The three congruence classes bounding mixed shifts for a unitary-perfect
number whose only repeated odd prime is 3 and whose ternary exponent is five. -/
namespace FiveCount
open Finset FixedCore.ParityLedger
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private theorem three_donor_budget {a:ℕ} {S:Finset ℕ} (ha : 0<a)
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

theorem actual_three_residues {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (u : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (five : n.factorization 3=5) :
    ((n.primeFactors.erase 3).filter counted).card + 36*((2^(padicValNat 2 n)+1).factorization 3) ≤
      19*((n.primeFactors.erase 3).filter (fun p=>p%480=31)).card +
      18*((n.primeFactors.erase 3).filter (fun p=>p%1920=127)).card +
        3*((n.primeFactors.erase 3).filter (fun p=>p%1920=1663)).card + 207 := by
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
  have card (Q : ℕ→Prop) [DecidablePred Q] :
      (S.filter Q).card ≤ ((n.primeFactors.erase 3).filter Q).card := by
    apply card_le_card
    intro p hp
    obtain ⟨mem,qual⟩ := mem_filter.mp hp
    have prime_mem := mem_of_mem_erase (mem_filter.mp mem).1
    have p3 : p≠3 := fun eq => no3 (eq ▸ mem)
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨p3,prime_mem⟩,qual⟩
  have c31 := card (fun p=>p%480=31)
  have c127 := card (fun p=>p%1920=127)
  have c1663 := card (fun p=>p%1920=1663)
  have packed := three_residues S prS no3 close square own
  have donor := three_donor_budget ha pr bal
  change (S.filter (fun p=>3∣p+1)).card+(2^a+1).factorization 3≤5 at donor
  rw [←counted_support_eq,←Nat.factorization_def n Nat.prime_two]
  change (S.filter counted).card+36*(2^a+1).factorization 3≤_
  omega

#print axioms actual_three_residues
end FiveCount
