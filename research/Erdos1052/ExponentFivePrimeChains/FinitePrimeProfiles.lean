import PrimeVertices

namespace AffineSieve

theorem locked_nodes {e b u : ℕ} (hb : 4≤b) (odd : Odd e) (e3 : 3≤e)
    (h : (2^e-1)*u ≡ 1 [MOD b.factorial]) (s j : ℕ) :
    node (2^e) (u+b.factorial*s) j ≡ 7 [MOD 24] ∧
    ∀ p : ℕ, p.Prime → p≤b → ¬p∣node (2^e) (u+b.factorial*s) j ∧
      (p≠2 → ¬p∣node (2^e) (u+b.factorial*s) j+1) := by
  have h7 := class_seven hb odd e3 h
  have u0 : 0<u := by change u%24=7%24 at h7; omega
  have a2 : 2≤2^e := Nat.le_self_pow (by omega) _
  have a1 : 1≤2^e := by omega
  have all (m : ℕ) (dm : m∣b.factorial) :
      (node (2^e) (u+b.factorial*s) j : ZMod m)=(u : ZMod m) := by
    have prod := fixed_mod a1 dm h
    have f : (↑(2^e : ℕ) : ZMod m)*(u : ZMod m)=u+1 := by linear_combination prod
    have z := (ZMod.natCast_eq_zero_iff b.factorial m).mpr dm
    rw [cast_node a2 (by omega)]
    push_cast
    push_cast at f
    simp [z,orbit_of_mul f]
  constructor
  · exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp
      (all 24 (show (4:ℕ).factorial ∣ b.factorial from Nat.factorial_dvd_factorial hb))).trans h7
  intro p hp low
  let : Fact p.Prime := ⟨hp⟩
  have d := hp.dvd_factorial.mpr low
  have prod := fixed_mod a1 d h
  have u_not : (u : ZMod p)≠0 := fun z=>by simp [z] at prod
  refine ⟨fun bad=>u_not ((all p d).symm.trans ((ZMod.natCast_eq_zero_iff _ p).mpr bad)),?_⟩
  intro p2 bad
  have z := (ZMod.natCast_eq_zero_iff _ p).mpr bad
  push_cast at z prod
  rw [all p d] at z
  have a_not : (2:ZMod p)≠0 := by
    change ((2:ℕ):ZMod p)≠0
    intro zz
    exact p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp zz))
  have badProd : (2 : ZMod p)^e * (u : ZMod p)=0 := by linear_combination prod+z
  exact mul_ne_zero (pow_ne_zero _ a_not) u_not badProd

/-- A single class of genuine starts survives the finite screen at every vertex,
remains admissible at all primes, and gives unboundedly many actual primes at
each chosen individual vertex of the requested path. -/
theorem finite_prime_profiles (r B : ℕ) :
    ∃ e u Q : ℕ, e.Prime ∧ 3≤e ∧ B<e ∧ 0<Q ∧ Restricted (2^e) r Q u ∧
      (∀ s j : ℕ, node (2^e) (u+Q*s) j ≡ 7 [MOD 24] ∧
        ∀ p : ℕ, p.Prime → p≤B → ¬p∣node (2^e) (u+Q*s) j ∧
          (p≠2 → ¬p∣node (2^e) (u+Q*s) j+1)) ∧
      ∀ j<r, ∀ T : ℕ, ∃ s : ℕ, T<node (2^e) (u+Q*s) j ∧ (node (2^e) (u+Q*s) j).Prime := by
  let b := B+4
  obtain ⟨e,hp,e3,large,re,_⟩ := unbounded_width r b
  obtain ⟨u,eq,res⟩ := class_for_width hp large re
  have odd := hp.odd_of_ne_two (by omega)
  have b4 : 4≤b := by dsimp [b];omega
  have h7 := class_seven b4 odd e3 eq
  have up : 0<u := by change u%24=7%24 at h7;omega
  refine ⟨e,u,b.factorial,hp,e3,by dsimp [b] at large;omega,b.factorial_pos,res,?_,?_⟩
  · intro s j
    obtain ⟨c,tests⟩ := locked_nodes b4 odd e3 eq s j
    exact ⟨c,fun p prime lim=>tests p prime (by dsimp [b];omega)⟩
  · intro j hj T
    exact prime_at (Nat.le_self_pow (by omega) _) b.factorial_pos up res hj T

#print axioms finite_prime_profiles
end AffineSieve
