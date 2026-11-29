import ActualRough

/-! A binary seed with arbitrarily prescribed large children under the
entire registered exponent-five sieve. Below 258 the prime divisors of
the seed's shift are controlled exactly. -/
namespace MersenneSiblings
open Finset

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

private def D : ℕ := 8*((257:ℕ).factorial)^2
private theorem small_sq {q : ℕ} (pos : 0<q) (le : q≤257) : q^2∣D := by
  exact (pow_dvd_pow_of_dvd (Nat.dvd_factorial pos le) 2).trans (dvd_mul_left _ _)

private theorem owner_class {P : ℕ} (pos : 0<P) (co : P.Coprime D) (L : ℕ) :
    ∃r : ℕ, L<r ∧ r.Prime ∧ r ≡ 90677 [MOD D] ∧ r+1 ≡ P [MOD P^2] := by
  let x := Nat.chineseRemainder (co.pow_left 2) (P-1) 90677
  have fst := x.property.1
  have snd := x.property.2
  have pm : (P-1).Coprime P := by
    have h : (P-1+1).Coprime (P-1) := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
    simpa [Nat.sub_add_cancel pos] using h.symm
  have key : Nat.Prime 90677 := by norm_num1
  have ac : (x:ℕ).Coprime (P^2*D) := by
    apply Nat.Coprime.mul_right
    · change Nat.gcd _ _ = 1
      rw [fst.gcd_eq]
      exact pm.pow_right 2
    · change Nat.gcd _ _ = 1
      rw [snd.gcd_eq]
      exact (show Nat.Coprime 90677 8 by decide).mul_right
        ((key.coprime_factorial_of_lt (by decide : 257<90677)).pow_right 2)
  have dp : 0<D := Nat.mul_pos (by decide : 0<8) (pow_pos (Nat.factorial_pos _) 2)
  obtain ⟨r,rl,prime,h⟩ := Nat.forall_exists_prime_gt_and_modEq L (Nat.mul_pos (pow_pos pos 2) dp).ne' ac
  have e := ((h.of_dvd (dvd_mul_right (P^2) D)).trans fst).add_right 1
  rw [Nat.sub_add_cancel pos] at e
  exact ⟨r,rl,prime,(h.of_dvd (dvd_mul_left D (P^2))).trans snd,e⟩

private theorem exponent_residue {r a : ℕ} (ra : r=2*a+1) (eq : r ≡ 90677 [MOD D]) :
    a ≡ 45338 [MOD 2*(257:ℕ).factorial] := by
  have m : 2*(2*(257:ℕ).factorial)∣D := by
    have fd := dvd_pow_self (257:ℕ).factorial (by decide : 2≠0)
    simpa only [D, ←Nat.mul_assoc] using Nat.mul_dvd_mul (by decide : 2*2∣8) fd
  have e : 2*a+1 ≡ 2*45338+1 [MOD 2*(2*(257:ℕ).factorial)] := ra ▸ eq.of_dvd m
  exact Nat.ModEq.mul_left_cancel' (by decide : 2≠0) (Nat.ModEq.add_right_cancel' 1 e)

private theorem power_reduce {q k : ℕ} (h : (2:ZMod q)^k=1) (a : ℕ) :
    (2:ZMod q)^a = 2^(a%k) := by
  calc (2:ZMod q)^a = 2^(k*(a/k)+a%k) := by rw [Nat.div_add_mod]
       _ = 2^(a%k) := by rw [pow_add,pow_mul,h,one_pow,one_mul]

theorem small_binary_factors {a : ℕ} (modulus : a ≡ 45338 [MOD 2*(257:ℕ).factorial]) :
    (∀q : ℕ, q.Prime → 2<q → q≤257 → (q∣2^a+1 ↔ q=5)) ∧ ¬25∣2^a+1 := by
  have modsmall (m : ℕ) (pos : 0 < m) (bound : m≤257) : a ≡ 45338 [MOD m] :=
    modulus.of_dvd ((Nat.dvd_factorial pos bound).trans (dvd_mul_left ..))
  constructor
  · intro q prime odd small
    have : Fact q.Prime := ⟨prime⟩
    have nz : (2:ZMod q)≠0 := by
      intro z
      have dv := (ZMod.natCast_eq_zero_iff 2 q).1 (by simpa using z)
      have le := Nat.le_of_dvd (by decide : 0<2) dv
      omega
    have period := ZMod.pow_card_sub_one_eq_one nz
    have red := power_reduce period a
    rw [show a%(q-1)=45338%(q-1) from modsmall (q-1) (by omega) (by omega)] at red
    have same : ((2^a+1:ℕ):ZMod q)=((2^(45338%(q-1))+1:ℕ):ZMod q) := by
      push_cast
      rw [red]
    have cert : ∀ j∈range 258, j.Prime → 2<j → (j∣2^(45338%(j-1))+1 ↔ j=5) := by decide +kernel
    rw [← cert q (mem_range.mpr (by omega)) prime odd,
      ← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_zero_iff,same]
  · intro dv
    have z := (ZMod.natCast_eq_zero_iff _ 25).2 dv
    push_cast at z
    rw [power_reduce (by decide : (2:ZMod 25)^20=1) a,
      show a%20=18 from modsmall 20 (by decide) (by decide)] at z
    exact (by decide : (2:ZMod 25)^18+1≠0) z

private theorem checked_sieve {r a : ℕ} (high : 262≤a) (ra : r=2*a+1) (eq : r ≡ 90677 [MOD D]) :
    Core243Sieve.registeredSieve a ∧ a%4=2 ∧ ¬3∣a := by
  have eight := eq.of_dvd (dvd_mul_right 8 _)
  have r8 : r%8=5 := eight
  have a4 : a%4=2 := by omega
  have three := eq.of_dvd ((dvd_pow_self 3 (by decide : 2≠0)).trans (small_sq (by decide) (by decide)))
  have r3 : r%3=2 := three
  refine ⟨⟨high,?_,?_,by omega⟩,a4,by omega⟩
  · intro d lo hi _ bad
    have ds := Nat.dvd_factorial (by omega : 0<d) hi
    have m : 2*(2*d)∣D := by
      have fd : (257:ℕ).factorial ∣ (257:ℕ).factorial^2 := dvd_pow_self _ (by decide : 2≠0)
      simpa only [D, ←Nat.mul_assoc] using Nat.mul_dvd_mul (by decide : 2*2∣8) (ds.trans fd)
    have e : 2*a+1 ≡ 2*45338+1 [MOD 2*(2*d)] := ra ▸ eq.of_dvd m
    have aeq := Nat.ModEq.mul_left_cancel' (by decide : 2≠0) (Nat.ModEq.add_right_cancel' 1 e)
    have cert : ∀ b∈Finset.Icc 10 257, 45338%(2*b)≠b := by decide +kernel
    exact cert d (mem_Icc.mpr ⟨lo,hi⟩) ((Eq.symm aeq).trans bad)
  · intro d mem bad
    have alld : ∀ x∈({512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288}:Finset ℕ), 4∣x := by decide
    have md : d∣a := by
      have z := Nat.div_add_mod a (2*d)
      rw [bad] at z
      exact ⟨2*(a/(2*d))+1,z.symm.trans (by ring)⟩
    have := (alld d mem).trans md
    omega

/-- The local seed is a prime factor of the actual binary expression at
a fully sieved exponent. No existence of a unitary-perfect completion is assumed. -/
theorem fully_sieved_owner {P : ℕ} (pos : 0<P) (sf : Squarefree P)
    (large : ∀ q∈P.primeFactors, 257<q) (L : ℕ) :
    ∃a r : ℕ, L<a ∧ L<r ∧ Core243Sieve.registeredSieve a ∧ a%4=2 ∧ ¬3∣a ∧
      r.Prime ∧ r=2*a+1 ∧ r∣2^a+1 ∧ P∣r+1 ∧
      (∀ q : ℕ, q.Prime → 2<q → q≤257 → (q∣2^a+1 ↔ q=5)) ∧ ¬25∣2^a+1 ∧
      (∀ q : ℕ, q.Prime → q∣P → ¬q^2∣r+1) ∧
      (∀ q : ℕ, q.Prime → q≤257 →
        (q∣r+1 ↔ q∈({2,3,7,17,127}:Finset ℕ)) ∧ ¬q^2∣r+1) := by
  have co : P.Coprime D := by
    apply Nat.coprime_of_dvd
    intro q pr qp qd
    have big := large q (Nat.mem_primeFactors.mpr ⟨pr,qp,pos.ne'⟩)
    rcases pr.dvd_mul.mp qd with small | fac
    · have le := Nat.le_of_dvd (by decide : 0<8) small;omega
    · have le := pr.dvd_factorial.mp (pr.dvd_of_dvd_pow fac);omega
  obtain ⟨r,rl,pr,eq,ep⟩ := owner_class pos co (2*(L+262)+4)
  let a := r/2
  have r8 : r%8=5 := eq.of_dvd (dvd_mul_right 8 _)
  have ra : r=2*a+1 := by dsimp [a];omega
  have ⟨sieve,mod4,no3⟩ := checked_sieve (by omega : 262≤a) ra eq
  have exactP := (ep.dvd_iff (dvd_pow_self P (by decide : 2≠0))).2 (dvd_refl P)
  have bin := small_binary_factors (exponent_residue ra eq)
  refine ⟨a,r,by omega,by omega,sieve,mod4,no3,pr,ra,Core243Sieve.half_fermat pr r8,exactP,bin.1,bin.2,?_,?_⟩
  · intro q pq qp bad
    have sq := (ep.dvd_iff (pow_dvd_pow_of_dvd qp 2)).1 bad
    exact Nat.squarefree_iff_prime_squarefree.mp sf q pq (by simpa [pow_two] using sq)
  · intro q pq small
    have e := (eq.of_dvd (small_sq pq.pos small)).add_right 1
    have cert : ∀j ∈ range 258, Nat.Prime j →
        (j∣90678 ↔ j∈({2,3,7,17,127}:Finset ℕ)) ∧ ¬j^2∣90678 := by decide +kernel
    have b := cert q (mem_range.mpr (by omega)) pq
    exact ⟨(e.dvd_iff (dvd_pow_self q (by decide : 2≠0))).trans b.1,
      fun bad=>b.2 ((e.dvd_iff (dvd_refl _)).mp bad)⟩

#print axioms fully_sieved_owner
end MersenneSiblings


/- Simultaneous allocation of all specified eligible Mersenne children to
one prime divisor of a binary term at a fully sieved exponent. -/
namespace MersenneSiblings
open Finset

set_option maxRecDepth 12000

private theorem squarefree_product {T : Finset ℕ} (prime : ∀p∈T,p.Prime) :
    Squarefree (∏ p∈T,p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    have pr : x.Prime := prime x (mem_insert_self ..)
    have px : ∀q∈S, q.Prime := fun q h=>prime _ (mem_insert_of_mem h)
    rw [prod_insert hx,Nat.squarefree_mul]
    · exact ⟨pr.squarefree,ih px⟩
    · apply Nat.coprime_prod_right_iff.mpr
      intro y hy
      exact (Nat.coprime_primes pr (px y hy)).2 (fun eq=>hx (eq ▸ hy))

private theorem small_mersenne {q : ℕ} (prime : q.Prime) (ge : 3<q) (small : q≤257)
    (reserved : q≠31) {w : ℕ} (power : q+1=2^w) : q=7 ∨ q=127 := by
  have low : w<9 := by
    by_contra! h
    have b := Nat.pow_le_pow_right (by decide : 0<2) h
    omega
  have tab : ∀ k∈range 9, let p := 2^k-1; p.Prime → 3<p → p≠31 → p=7 ∨ p=127 := by decide
  have qeq : q=2^w-1 := by omega
  exact qeq ▸ tab w (mem_range.mpr low) (qeq ▸ prime) (qeq ▸ ge) (qeq ▸ reserved)

/-- A complete registered exponent sieve, all small binary primes, and the
entire requested Mersenne sibling family hold at the same witness. -/
theorem fully_sieved_mersenne_family {F : Finset ℕ} (pr : ∀q∈F,q.Prime) (no31 : 31∉F)
    (mers : ∀q∈F, 3<q ∧ ∃w : ℕ, q+1=2^w) (L : ℕ) :
    ∃a r : ℕ, L<a ∧ L<r ∧ Core243Sieve.registeredSieve a ∧ a%4=2 ∧ ¬3∣a ∧
      r.Prime ∧ r=2*a+1 ∧ r∣2^a+1 ∧
      (∀q∈F, q∣r+1 ∧ ¬q^2∣r+1) ∧
      (∀q : ℕ, q.Prime → 2<q → q≤257 → (q∣2^a+1 ↔ q=5)) ∧ ¬25∣2^a+1 ∧
      (∀q : ℕ, q.Prime → q≤257 →
        (q∣r+1 ↔ q∈({2,3,7,17,127}:Finset ℕ)) ∧ ¬q^2∣r+1) := by
  let T := F.filter (fun q=>257<q)
  have prime : ∀q∈T,q.Prime := fun q h=>pr q (mem_filter.mp h).1
  have big : ∀q∈(∏p∈T,p).primeFactors, 257<q := by
    rw [Nat.primeFactors_prod prime]
    exact fun q h=>(mem_filter.mp h).2
  obtain ⟨a,r,la,lr,sv,mod4,no3,primeR,edge,seed,prod,bin,no25,single,small⟩ :=
    fully_sieved_owner (Finset.prod_pos (fun p hp=>(prime p hp).pos)) (squarefree_product prime) big L
  refine ⟨a,r,la,lr,sv,mod4,no3,primeR,edge,seed,?_,bin,no25,small⟩
  intro q hq
  by_cases ge : 257<q
  · have div := Finset.dvd_prod_of_mem (fun p : ℕ=>p) (show q∈T from mem_filter.mpr ⟨hq,ge⟩)
    exact ⟨div.trans prod,single q (pr q hq) div⟩
  · obtain ⟨low,w,power⟩ := mers q hq
    have eq := small_mersenne (pr q hq) low (by omega) (fun e=>no31 (e ▸ hq)) power
    obtain ⟨div,once⟩ := small q (pr q hq) (by omega)
    exact ⟨div.mpr (by rcases eq with rfl|rfl <;> decide),once⟩

#print axioms fully_sieved_mersenne_family
end MersenneSiblings
