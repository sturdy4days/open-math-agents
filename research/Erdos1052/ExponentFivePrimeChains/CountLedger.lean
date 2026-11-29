import CountInputs

/-! Binary weight left after parity exceptions and the exclusive 61–31 component. -/
namespace FiveCount
open Finset FixedCore.ParityLedger

theorem vtwo {x k : ℕ} (nz:x≠0) (lo:2^k∣x) (high:¬2^(k+1)∣x) : x.factorization 2=k := by
  have low := (Nat.prime_two.pow_dvd_iff_le_factorization nz).mp lo
  have upper := mt (Nat.prime_two.pow_dvd_iff_le_factorization nz).mpr high
  omega

theorem even_budget {a:ℕ} {S:Finset ℕ} (ha : 0<a)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*243) (bal : FixedCore.Balanced 243 a S) :
    (S.filter (fun p=>Even (width p))).card + 2*((2^a+1).factorization 3) ≤ 10 := by
  have oddS (p) (h:p∈S) : p≠2 := by
    rintro rfl
    exact (pr _ h).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
  have b := all_even_shifts ha (by decide : Odd 243) bal pr oddS
  have prime243 : (243:ℕ).primeFactors={3} := Nat.primeFactors_prime_pow (by decide : 5≠0) Nat.prime_three
  have empty : residueTwo (243:ℕ).primeFactors = ∅ := by rw [prime243]; decide
  have no3 : 3∉S := fun h=>(pr _ h).2 (dvd_mul_of_dvd_right (by decide) _)
  simp only [empty,sum_empty,zero_add,if_pos (by decide : 3∣243),if_neg no3,add_zero] at b
  change (S.filter (fun p=>Even (width p))).card + _ + 2*rootUse a 243 3 ≤ 2*(243:ℕ).factorization 3 at b
  have e5 : (243:ℕ).factorization 3=5 := by change (3^5:ℕ).factorization 3=5; rw [Nat.prime_three.factorization_pow,Finsupp.single_eq_same]
  rw [e5] at b
  dsimp [rootUse] at b
  omega

theorem forced_pair {a:ℕ} {S:Finset ℕ} (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*243)
    (bal : FixedCore.Balanced 243 a S) : 61∈S ∧ 31∈S := by
  have a61 := FixedCore.forced (F:=∅) (by decide : Odd 243) bal pr (empty_subset S)
    (by decide : Nat.Prime 61) (by decide) (by decide) (by norm_num [FixedCore.supply,sigma243])
  exact ⟨a61,FixedCore.forced (F:={61}) (by decide : Odd 243) bal pr
    (singleton_subset_iff.mpr a61) (by decide : Nat.Prime 31) (by decide) (by decide) (by norm_num [FixedCore.supply,sigma243])⟩

theorem binary_sum {a:ℕ} {S:Finset ℕ} (ha : 0<a) (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*243)
    (eq : (2^a+1)*244*(∏p∈S,(1+p))=2^(a+1)*243*(∏p∈S,p)) :
    2+(∑p∈S,width p)=a+1 := by
  have pow2 := dvd_pow_self 2 ha.ne'
  have n2 : ¬2∣2^a+1 := fun d=> (by decide : ¬2∣1) ((Nat.dvd_add_right pow2).mp d)
  have no (p) (h:p∈S) : ¬2∣p := by
    intro d
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (pr p h).1).mp d
    exact (pr _ h).2 (e ▸ dvd_mul_of_dvd_left pow2 _)
  have nonzero (p) (h:p∈S) := (pr p h).1.ne_zero
  have zero (p) (h:p∈S) := Nat.factorization_eq_zero_of_not_dvd (no p h)
  have ident := congrArg (fun z:ℕ=>z.factorization 2) eq
  rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr (fun p _ => by omega)),
    Nat.factorization_mul (by positivity) (by decide),Nat.factorization_prod (g:=fun p=>1+p) (fun p (_:p∈S)=>by omega),
    Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr nonzero),
    Nat.factorization_mul (by positivity) (by decide),Nat.factorization_prod nonzero] at ident
  simp only [Finsupp.add_apply,Finsupp.finsetSum_apply,Nat.factorization_eq_zero_of_not_dvd n2,
    Nat.prime_two.factorization_pow,Finsupp.single_eq_same,show (244:ℕ).factorization 2=2 by exact vtwo (by decide) (by decide) (by decide),
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2∣243),zero_add,add_zero,sum_eq_zero zero] at ident
  exact ident

theorem triple_le {a:ℕ} {S:Finset ℕ} (ha : 0<a) (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*243)
    (bal : FixedCore.Balanced 243 a S)
    (eq : (2^a+1)*244*(∏p∈S,(1+p))=2^(a+1)*243*(∏p∈S,p)) :
    3*(S.filter counted).card+2*((2^a+1).factorization 3)≤a+3 := by
  obtain ⟨m61,m31⟩ := forced_pair pr bal
  have b := even_budget ha pr bal
  have s := binary_sum ha pr eq
  have point (p : ℕ) (_:p∈S) :
      (if counted p then 1 else 0)*3 + (if p=61 then 1 else 0) +
        (if p=31 then 5 else 0) ≤ width p+(if Even (width p) then 1 else 0) := by
    by_cases d : p=61
    · subst p
      have v : width 61=1 := vtwo (by decide) (by decide) (by decide)
      have o : ¬counted 61 := fun h=>(by decide : ¬4∣61+1) h.1
      rw [v,if_neg o];decide
    by_cases t : p=31
    · subst p
      have v : width 31=5 := vtwo (by decide) (by decide) (by decide)
      have o : ¬counted 31 := fun h=>h.2 (by rw [show (31+1:ℕ).factorization 2=5 from v]; decide)
      rw [v,if_neg o];decide
    simp only [if_neg d,if_neg t,add_zero]
    by_cases c : counted p
    · have z := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+p≠0)).mp
        (show 2^2∣1+p by simpa [Nat.add_comm] using c.1)
      change 2≤width p at z
      by_cases eq2 : width p=2
      · rw [eq2,if_pos c];decide
      · rw [if_pos c];omega
    · simp [c]
  have all := sum_le_sum point
  simp only [sum_add_distrib,←sum_mul,sum_boole,sum_ite_eq',if_pos m31] at all
  simp only [Nat.cast_id,Finset.filter_eq',if_pos m61,card_singleton] at all
  change 3*(S.filter (fun p=>counted p)).card+_≤_
  omega

theorem actual_triple {n:ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (u : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (five : n.factorization 3=5) :
    3*((n.primeFactors.erase 3).filter counted).card+2*((2^(padicValNat 2 n)+1).factorization 3)
      ≤padicValNat 2 n+3 := by
  obtain ⟨ha,pr,bal,e⟩ := data unit u five
  have h := triple_le ha pr bal e
  rw [counted_support_eq] at h
  simpa only [Nat.factorization_def n Nat.prime_two] using h

#print axioms actual_triple
end FiveCount
