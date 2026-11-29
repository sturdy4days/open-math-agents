import ActualSource
import Mathlib.NumberTheory.Multiplicity

/-! A valuation identity for a prime dividing a unitary Euler factor. -/
namespace ThickSource

/-- The first term on the right tests the base modulo q²; the second records powers
of q in the supplying exponent. -/
theorem source_valuation {q b e : ℕ} (pr : q.Prime) (odd : Odd q) (base : 1<b)
    (ep : 0<e) (dv : q∣b^e+1) :
    padicValNat q (b^e+1) = padicValNat q (b^(q-1)-1)+padicValNat q e := by
  let : Fact q.Prime := ⟨pr⟩
  let x := b^e
  let y := b^(q-1)
  let k := (q-1)/2
  have qlo : 3≤q := by have := pr.two_le; obtain ⟨i,hi⟩ := odd; omega
  have kval : 2*k=q-1 := by dsimp [k]; obtain ⟨i,hi⟩ := odd; omega
  have kz : 0<k := by omega
  have xgt : 1<x := one_lt_pow' base ep.ne'
  have ygt : 1<y := one_lt_pow' base (by omega)
  have notX : ¬q∣x := fun d => pr.not_dvd_one ((Nat.dvd_add_right d).mp dv)
  have notB : ¬q∣b := fun d => notX (d.trans (dvd_pow_self b ep.ne'))
  have cop := ((Nat.Prime.coprime_iff_not_dvd pr).mpr notB).symm
  have ferme : q∣y-1 := Nat.dvd_of_mod_eq_zero (Nat.pow_card_sub_one_sub_one_mod_card pr cop)
  have notY : ¬q∣y := fun d => notB (pr.dvd_of_dvd_pow d)
  have left := padicValNat.pow_sub_pow odd ygt ferme notY ep.ne'
  have notXm : ¬q∣x-1 := by
    intro d
    have both := Nat.dvd_sub dv d
    change q∣x+1-(x-1) at both
    rw [show x+1-(x-1)=2 by omega] at both
    have := Nat.le_of_dvd (by decide : 0<2) both
    omega
  have split : x^2-1=(x-1)*(x+1) := by
    simpa [Nat.mul_comm] using (Nat.pow_two_sub_pow_two x 1)
  have dvdSq : q∣x^2-1 := split ▸ dvd_mul_of_dvd_right dv (x-1)
  have sqgt : 1<x^2 := one_lt_pow' xgt (by decide)
  have right := padicValNat.pow_sub_pow odd sqgt dvdSq (fun d=>notX (pr.dvd_of_dvd_pow d)) kz.ne'
  have nk : ¬q∣k := by intro d; have := Nat.le_of_dvd kz d; dsimp [k] at *; omega
  have same : (x^2)^k=y^e := by
    dsimp only [x,y]
    rw [←pow_mul,←pow_mul,←pow_mul]
    congr 1
    rw [kval,Nat.mul_comm]
  simp only [one_pow,padicValNat.eq_zero_of_not_dvd nk,Nat.add_zero,same] at right left
  rw [split,padicValNat.mul (by omega) (by omega),padicValNat.eq_zero_of_not_dvd notXm,zero_add] at right
  exact right.symm.trans left

/-- A multiplicity-one odd prime supplied by b^e+1 cannot divide e, and b is
non-Wieferich at q. The statement applies to every odd simple divisor. -/
theorem simple_nonwieferich {q b e : ℕ} (pr : q.Prime) (odd : Odd q)
    (base : 1<b) (ep : 0<e) (dv : q∣b^e+1) (one : ¬q^2∣b^e+1) :
    ¬q∣e ∧ padicValNat q (b^(q-1)-1)=1 ∧ ¬q^2∣b^(q-1)-1 := by
  let : Fact q.Prime := ⟨pr⟩
  have sourceNZ : b^e+1≠0 := by omega
  have val1 : 1≤padicValNat q (b^e+1) :=
    (padicValNat_dvd_iff_le sourceNZ).mp (by simpa using dv)
  have val2 : ¬2≤padicValNat q (b^e+1) := fun h=>one ((padicValNat_dvd_iff_le sourceNZ).mpr h)
  have notB : ¬q∣b := by
    intro h
    have d := h.trans (dvd_pow_self b ep.ne')
    exact pr.not_dvd_one ((Nat.dvd_add_right d).mp dv)
  have cop := ((Nat.Prime.coprime_iff_not_dvd pr).mpr notB).symm
  have f := Nat.dvd_of_mod_eq_zero (Nat.pow_card_sub_one_sub_one_mod_card pr cop)
  have fq : b^(q-1)-1≠0 := by
    have := one_lt_pow' base (by have := pr.two_le; omega : q-1≠0)
    omega
  have fv : 1≤padicValNat q (b^(q-1)-1) := (padicValNat_dvd_iff_le fq).mp (by simpa using f)
  have id := source_valuation pr odd base ep dv
  refine ⟨?_,by omega,?_⟩
  · intro qe
    have : 1≤padicValNat q e := (padicValNat_dvd_iff_le ep.ne').mp (by simpa using qe)
    omega
  · intro sq
    have hf := (padicValNat_dvd_iff_le fq).mp sq
    omega

/-- In a unitary-perfect integer, the valuation-one input follows from the
global product, for every actual supplying prime. -/
theorem actual_nonwieferich {n q b : ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (qm : q∈n.primeFactors) (q2 : q≠2) (simple : ¬q^2∣n)
    (bm : b∈n.primeFactors) (d : q∣b^n.factorization b+1) :
    ¬q∣n.factorization b ∧ padicValNat q (b^(q-1)-1)=1 ∧ ¬q^2∣b^(q-1)-1 := by
  let f := fun p : ℕ => p^n.factorization p+1
  have balance : ∏p∈n.primeFactors,f p=2*n := by
    simpa [f,Nat.add_comm] using OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul up
  have pr := Nat.prime_of_mem_primeFactors qm
  have bp := Nat.prime_of_mem_primeFactors bm
  have e := bp.factorization_pos_of_dvd up.2.ne' (Nat.dvd_of_mem_primeFactors bm)
  apply simple_nonwieferich pr (pr.odd_of_ne_two q2) bp.one_lt e d
  intro sq
  have ds : f b∣2*n := balance ▸ Finset.dvd_prod_of_mem f bm
  exact simple ((((Nat.coprime_primes pr Nat.prime_two).mpr q2).pow_left 2).dvd_of_dvd_mul_left (sq.trans ds))

#print axioms source_valuation
#print axioms simple_nonwieferich
#print axioms actual_nonwieferich
end ThickSource
