import EffectiveSeven
import UnitarySeven

/-! An explicit upper bound for actual unitary-perfect numbers with a fixed
repeated odd part and a cap on their simple prime factors seven modulo 24. -/
namespace ClassSeven
open Finset OMA.R_Erdos1052_erdos_1052_R2

def unitaryUpper (c h : ℕ) : ℕ :=
  (range (sevenThreshold c h)).sup fun a =>
    let b := 2^a*c
    b*(FixedCore.sigma b).factorial

theorem effective_unitary_upper {n c h : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (core : repeatedOddPart n=c) (cap : (simpleSeven n).card≤h) : n≤unitaryUpper c h := by
  classical
  have split := decompose unit
  dsimp only [repeatedOddPart] at core
  dsimp only at split
  rw [core] at split
  obtain ⟨hc,_,S,sub,pr,bal,nEq,_⟩ := split
  let a := n.factorization 2
  let b := 2^a*c
  have b0 : b≠0 := mul_ne_zero (by positivity) hc.pos.ne'
  have small : S.filter (fun p => p%24=7) ⊆ simpleSeven n := by
    intro p hm
    obtain ⟨ps,res⟩ := mem_filter.mp hm
    have pn : p∣n := by rw [nEq]; exact dvd_mul_of_dvd_right (dvd_prod_of_mem _ ps) _
    have val := simple_member (b:=b) b0 pr ps
    rw [←show n=b*∏q∈S,q from nEq] at val
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(pr p ps).1,pn,unit.2.ne'⟩,val,res⟩
  have less := effective_seven_bound hc pr bal ((card_le_card small).trans cap)
  have am : a∈range (sevenThreshold c h) := mem_range.mpr less
  have div : (∏p∈S,p) ∣ (FixedCore.sigma b).factorial := by
    rw [←prod_Ico_id_eq_factorial]
    apply prod_dvd_prod_of_subset
    intro p hp
    have j := mem_Icc.mp (sub hp)
    change p∈Ico 1 (FixedCore.sigma b+1)
    exact mem_Ico.mpr ⟨(pr p hp).1.pos,Nat.lt_succ_of_le j.2⟩
  calc n = b*(∏p∈S,p) := nEq
       _ ≤ b*(FixedCore.sigma b).factorial := Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.factorial_pos _) div)
       _ ≤ unitaryUpper c h := le_sup (f:=fun a => (2^a*c)*(FixedCore.sigma (2^a*c)).factorial) am

#print axioms effective_unitary_upper
end ClassSeven
