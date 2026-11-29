import ActualRough

/-! No individual arithmetic progression of exponents two modulo four avoids
the new 61-collision obstruction. -/
namespace Core243Sieve

theorem forbidden_in_class (D b L : ℕ) (pos : 0<D) (bmod : b%4=2) :
    ∃ w q : ℕ, L<w ∧ L<q ∧ b≤w ∧ w ≡ b [MOD D] ∧ w%4=2 ∧ q.Prime ∧
      q∣2^w+1 ∧ ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → CorePath243.Sole n →
      n.factorization 3=5 → padicValNat 2 n≠w := by
  let N := max 61 D
  obtain ⟨q,a,pq,lo,qa,amod,div,all,rough⟩ := rough_forbidden_seed N (max L 2)
  have an : 2<a := (le_max_right ..).trans_lt lo
  have aL : L<a := (le_max_left ..).trans_lt lo
  have dN : D≤N := le_max_right ..
  have sN : 61≤N := le_max_left ..
  let r := a/2
  have ae : a=2*r := by dsimp [r];omega
  have ro : Odd r := by rw [Nat.odd_iff];omega
  have co : r.Coprime D := by
    apply Nat.coprime_of_dvd
    intro p pp pr pd
    have low := pp.two_le
    have ne2 : p≠2 := by
      rintro rfl
      exact ro.not_two_dvd_nat pr
    have ra : r∣a := ae ▸ dvd_mul_left r 2
    exact rough p (by omega) ((Nat.le_of_dvd pos pd).trans dN) (pr.trans ra)
  let f := D.totient
  have fp : 0<f := Nat.totient_pos.mpr pos
  let u := (b/2)*r^(f-1)
  let w := b*r^f
  have factor : w=a*u := by
    dsimp [w,u]
    have be : b=2*(b/2) := by omega
    calc
      b*r^f = b*(r^(f-1)*r) := by conv_lhs => rw [←Nat.sub_add_cancel fp, pow_succ]
      _ = (2*r)*((b/2)*r^(f-1)) := by
        conv_lhs => rw [be]
        ring
      _ = a*((b/2)*r^(f-1)) := by rw [←ae]
  have bo : Odd (b/2) := by rw [Nat.odd_iff];omega
  have uo : Odd u := bo.mul (ro.pow)
  have aw : a≤w := factor ▸ Nat.le_mul_of_pos_right _ uo.pos
  have bw : b≤w := Nat.le_mul_of_pos_right _ (pow_pos ro.pos _)
  have cls : w≡b [MOD D] := by
    simpa [w] using (Nat.ModEq.pow_totient co).mul_left b
  have w4 : w%4=2 := by
    obtain ⟨k,hk⟩ := uo
    obtain ⟨m,hm⟩ : ∃m:ℕ, a=4*m+2 := ⟨a/4,by omega⟩
    rw [factor,hk,hm,show (4*m+2)*(2*k+1)=2+4*(2*m*k+m+k) by ring,Nat.add_mul_mod_self_left]
  have seed : q∣2^w+1 := by
    rw [factor,pow_mul]
    simpa using div.trans (uo.nat_add_dvd_pow_add_pow (2^a) 1)
  exact ⟨w,q,aL.trans_le aw,by omega,bw,cls,w4,pq,seed,fun n hu sole e =>
    no_actual_of_collision pq (by omega) (all 61 (by decide) sN) seed hu sole e⟩

def sievePeriod : ℕ := 2^20 * (257:ℕ).factorial

private theorem same_sieve {w b : ℕ} (bw : b≤w) (w4 : w%4=2)
    (same : w ≡ b [MOD sievePeriod]) (hb : registeredSieve b) : registeredSieve w := by
  obtain ⟨large,shallow,deep,_⟩ := hb
  refine ⟨large.trans bw,?_,?_,by omega⟩
  · intro d low up hmem
    have fd := Nat.dvd_factorial (by omega : 0<d) up
    have md : 2*d ∣ sievePeriod := Nat.mul_dvd_mul (by decide) fd
    exact fun bad => shallow d low up hmem ((Eq.symm (same.of_dvd md)).trans bad)
  · intro d hmem
    have tab : ∀ d ∈ ({512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288} : Finset ℕ),
        2*d∣2^20 := by decide
    have div : 2*d∣sievePeriod := (tab d hmem).trans (dvd_mul_right _ _)
    exact fun bad => deep d hmem ((Eq.symm (same.of_dvd div)).trans bad)

/-- This includes classes whose modulus already tracks every original sieve. -/
theorem forbidden_in_every_sieved_class (D b L : ℕ) (pos : 0<D) (bmod : b%4=2)
    (good : registeredSieve b) : ∃ w q : ℕ, L<w ∧ L<q ∧ w≡b [MOD D] ∧
      registeredSieve w ∧ q.Prime ∧ q∣2^w+1 ∧
      ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → CorePath243.Sole n →
      n.factorization 3=5 → padicValNat 2 n≠w := by
  have sp : 0<sievePeriod := Nat.mul_pos (by decide) (Nat.factorial_pos _)
  obtain ⟨w,q,W,Q,bw,c,m,p,d,h⟩ := forbidden_in_class (D*sievePeriod) b L (Nat.mul_pos pos sp) bmod
  exact ⟨w,q,W,Q,c.of_dvd (dvd_mul_right ..),same_sieve bw m (c.of_dvd (dvd_mul_left ..)) good,p,d,h⟩

end Core243Sieve
#print axioms Core243Sieve.forbidden_in_every_sieved_class
