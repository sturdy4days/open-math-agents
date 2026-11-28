import OMAReductions.R_Erdos1052_erdos_1052_R1
import ForestPotential
import GridBasics

/-! Adapted from @strantalis's unitary-product and smooth-terminal argument in the
registered Erdős 1052 reduction, using @adammcarter's prime-power product identity.
Every nonterminal ordinary prime chooses the greatest prime factor of its successor. -/
namespace SevenForce
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

def ordinary (n : ℕ) := n.primeFactors.filter (3 < ·)
def child (p : ℕ) := (p + 1).primeFactors.sup id
def nonterminal (n : ℕ) := (ordinary n).filter (fun p => 3 < child p)
def component (p k : ℕ) : ℚ := (1 + (p : ℚ)^k) / (p : ℚ)^k
def encode (p : ℕ) : ℕ × ℕ := ((p+1).factorization 2-1, (p+1).factorization 3)

theorem child_mem {p : ℕ} (gt : 3 < child p) : child p ∈ (p+1).primeFactors := by
  have ne : (p+1).primeFactors.Nonempty := by
    by_contra! empty
    simp [child, empty] at gt
  simpa [child] using (sup_mem_of_nonempty (f := id) ne)

theorem le_child {p q : ℕ} (h : q ∈ (p+1).primeFactors) : q ≤ child p :=
  Finset.le_sup (f := id) h

private theorem collision {n a b q : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (ha : a∈n.primeFactors) (hb : b∈n.primeFactors) (ab : a≠b)
    (pq : q.Prime) (odd : q≠2)
    (da : q ∣ 1+a^n.factorization a) (db : q ∣ 1+b^n.factorization b) : q^2∣n := by
  let f := fun p => 1+p^n.factorization p
  have both := Finset.prod_dvd_prod_of_subset {a,b} n.primeFactors f
    (by intro z hz; simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl|rfl <;> assumption)
  have div : q^2∣2*n := by
    rw [←prod_eq_two_mul unit,sq]
    apply (mul_dvd_mul da db).trans
    simpa [f,ab] using both
  have cop := ((Nat.coprime_primes pq Nat.prime_two).mpr odd).pow_left 2
  exact cop.dvd_of_dvd_mul_left div

theorem ordinary_exp {n p : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (m : p ∈ ordinary n) : n.factorization p = 1 := by
  obtain ⟨pf, gt⟩ := mem_filter.mp m
  have prime := Nat.prime_of_mem_primeFactors pf
  have pos := prime.factorization_pos_of_dvd unit.2.ne' (Nat.dvd_of_mem_primeFactors pf)
  by_contra bad
  have sq := (prime.pow_dvd_iff_le_factorization unit.2.ne').mpr (show 2 ≤ n.factorization p by omega)
  have := (rep p).mp ⟨prime, by omega, sq⟩
  omega

theorem child_forest {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) :
    (∀ p ∈ nonterminal n, child p ∈ ordinary n) ∧ Set.InjOn child (nonterminal n : Set ℕ) := by
  have sub : nonterminal n ⊆ ordinary n := filter_subset ..
  have pf {p} (m : p ∈ ordinary n) : p ∈ n.primeFactors := (mem_filter.mp m).1
  have gt {p} (m : p ∈ nonterminal n) : 3 < child p := (mem_filter.mp m).2
  have dv {p} (m : p ∈ nonterminal n) : child p ∣ 1+p^n.factorization p := by
    simpa [ordinary_exp unit rep (sub m), Nat.add_comm] using
      Nat.dvd_of_mem_primeFactors (child_mem (gt m))
  constructor
  · intro p hp
    have prime := Nat.prime_of_mem_primeFactors (child_mem (gt hp))
    have d := (dv hp).trans (Finset.dvd_prod_of_mem (fun i => 1+i^n.factorization i) (pf (sub hp)))
    rw [prod_eq_two_mul unit] at d
    have nd : ¬child p ∣ 2 := by
      intro div
      have := Nat.le_of_dvd (by decide : 0<2) div
      have := gt hp
      omega
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨prime, (prime.dvd_mul.mp d).resolve_left nd, unit.2.ne'⟩, gt hp⟩
  · intro p hp r hr eq
    by_contra distinct
    have big := gt hp
    have prime := Nat.prime_of_mem_primeFactors (child_mem big)
    have dup := collision unit (pf (sub hp)) (pf (sub hr)) distinct prime (by omega)
      (dv hp) (eq.symm ▸ dv hr)
    have := (rep _).mp ⟨prime, by omega, dup⟩
    omega

theorem terminalProduct_bound {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (P : ℕ → ℚ)
    (one : ∀ q, 3 < q → 1 ≤ P q)
    (edges : ∀ p ∈ nonterminal n, gain p * P p ≤ P (child p)) :
    ∏ p ∈ ordinary n, gain p ≤ ∏ p ∈ ordinary n \ nonterminal n, gain p * P p := by
  obtain ⟨into,inj⟩ := child_forest unit rep
  have gpos {q : ℕ} (hq : q ∈ ordinary n) : 0 < gain q := by
    have pos : 0 < q := lt_trans (by decide : 0 < 3) (mem_filter.mp hq).2
    unfold gain
    positivity
  apply UnitaryForest.cancel_potential (filter_subset ..) child into inj gain (fun q => gain q * P q)
  · exact fun _ h => (gpos h).le
  · intro q hq
    exact mul_pos (gpos hq) (lt_of_lt_of_le zero_lt_one (one q (mem_filter.mp hq).2))
  · intro q hq
    exact le_mul_of_one_le_right (gpos hq).le (one q (mem_filter.mp hq).2)
  · intro p hp
    exact mul_le_mul_of_nonneg_left (edges p hp) (gpos (into p hp)).le

theorem terminal_decode {p n : ℕ} (mem : p∈ordinary n\nonterminal n) :
    gridValue (encode p)=p+1 := by
  obtain ⟨ord,nt⟩ := mem_sdiff.mp mem
  have pf := Nat.prime_of_mem_primeFactors (mem_filter.mp ord).1
  have large : 3<p := (mem_filter.mp ord).2
  have only {q} (mq : q∈(p+1).primeFactors) : q=2 ∨ q=3 := by
    have lo := (Nat.prime_of_mem_primeFactors mq).two_le
    have hi : ¬3<q := fun big => nt (mem_filter.mpr ⟨ord,big.trans_le (le_child mq)⟩)
    omega
  have two : 2∣p+1 := by
    have ⟨k,eq⟩ := pf.odd_of_ne_two (by omega)
    exact ⟨k+1,by omega⟩
  have pos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) two
  have e : (p+1).factorization 2-1+1 = (p+1).factorization 2 := by omega
  simp only [gridValue,encode,e]
  apply Nat.eq_of_factorization_eq (by positivity) (by omega)
  intro q
  rw [Nat.factorization_mul (by positivity) (by positivity),Nat.factorization_pow,
    Nat.factorization_pow,Nat.prime_two.factorization,Nat.prime_three.factorization]
  by_cases e2 : q=2
  · subst q; simp
  by_cases e3 : q=3
  · subst q; simp
  have absent : (p+1).factorization q=0 := by
    by_contra nz
    have memq : q∈(p+1).primeFactors := by
      rw [←Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr nz
    exact (only memq).elim e2 e3
  simp [Finsupp.smul_single,e2,e3,absent]

theorem terminal_inj (n : ℕ) : Set.InjOn encode (ordinary n\nonterminal n : Finset ℕ) := by
  intro x hx y hy eq
  have e := congrArg gridValue eq
  rw [terminal_decode hx,terminal_decode hy] at e
  omega
theorem unitary_ratio {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (apos : 0<n.factorization 2) (bpos : 0<n.factorization 3) :
    component 2 (n.factorization 2) * component 3 (n.factorization 3) *
      ∏ p∈ordinary n,gain p = 2 := by
  have nz := unit.2.ne'
  have pr : ∏ p∈n.primeFactors,(1+(p:ℚ)^n.factorization p) = 2*n := by
    exact_mod_cast prod_eq_two_mul unit
  have pd : ∏ p∈n.primeFactors,(p:ℚ)^n.factorization p = n := by
    exact_mod_cast prod_primeFactors_pow_self nz
  have val : ∏ p∈n.primeFactors,component p (n.factorization p)=2 := by
    simp only [component,prod_div_distrib,pr,pd]
    field_simp
  have mem2 : 2∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega
  have mem3 : 3∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega
  have eq : n.primeFactors = insert 2 (insert 3 (ordinary n)) := by
    ext p
    by_cases m2 : p=2
    · subst p; simp [mem2]
    by_cases m3 : p=3
    · subst p; simp [mem3]
    simp only [ordinary,mem_insert,m2,m3,mem_filter,false_or,iff_self_and]
    intro m
    have := (Nat.prime_of_mem_primeFactors m).two_le
    omega
  have small2 : 2∉ordinary n := by simp [ordinary]
  have small3 : 3∉ordinary n := by simp [ordinary]
  rw [eq,prod_insert (by simp [small2]),prod_insert small3,←mul_assoc] at val
  have agree (p : ℕ) (mem : p∈ordinary n) : component p (n.factorization p)=gain p := by
    obtain ⟨m,big⟩ := mem_filter.mp mem
    have prime := Nat.prime_of_mem_primeFactors m
    have pos := prime.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors m)
    have one : n.factorization p=1 := by
      by_contra bad
      have div := (prime.pow_dvd_iff_le_factorization nz).mpr (by omega : 2≤n.factorization p)
      have := (rep p).mp ⟨prime,by omega,div⟩
      omega
    simp [one,component,gain,add_comm]
  rwa [prod_congr rfl agree] at val
theorem component_upper {p a k : ℕ} (prime : p.Prime) (big : k≤a) :
    component p a ≤ component p k := by
  have pos : 0<(p:ℚ) := by exact_mod_cast prime.pos
  have one : 1≤(p:ℚ) := by exact_mod_cast prime.one_le
  have lb := pow_le_pow_right₀ one big
  unfold component
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

end SevenForce
