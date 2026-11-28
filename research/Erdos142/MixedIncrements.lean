import research.Erdos142.Diagonal

/-!
# Counterexamples to the upper bounds in Maran et al., Conjecture 4.3

The mixed van der Waerden numbers exhibit arbitrarily large relative and additive
violations of both proposed upper increment bounds. See `MixedIncrements.md`.
-/

namespace MixedIncrement

open Finset

/-- The mixed van der Waerden number with r-1 singleton colors and final length k. -/
noncomputable def W (k r : ℕ) : ℕ :=
  sInf {N : ℕ | r ≤ N - Set.IsAPOfLengthFree.maxCard k N}


/-- A valid coloring has no k-term progression in color `none` and uses each of the
remaining `r-1` colors on at most one point of the interval. -/
def HasValidColoring (k r N : ℕ) : Prop :=
  ∃ c : ℕ → Option (Fin (r-1)),
    (↑((Icc 1 N).filter (fun x => c x = none)) : Set ℕ).IsAPOfLengthFree k ∧
    ∀ x ∈ Icc 1 N, ∀ y ∈ Icc 1 N, c x ≠ none → c x = c y → x = y

private theorem extremum_owned {k N : ℕ} (hk : 2 ≤ k) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = Set.IsAPOfLengthFree.maxCard k N := by
  let C : Set ℕ := {n | ∃ S : Finset ℕ, ∃ (_ : S ⊆ Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k), S.card = n}
  have nonempty : C.Nonempty := by
    refine ⟨0,∅,by simp,?_,rfl⟩
    intro T inc ap
    have eq : T=∅ := Set.subset_empty_iff.mp (by simpa using inc)
    exact ((Set.not_isAPOfLength_empty (show 0 < (k:ℕ∞) by exact_mod_cast (show 0<k by omega))) (eq ▸ ap)).elim
  have bound : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S,hS,_,rfl⟩
    exact (card_mono hS).trans_eq (Nat.card_Icc 1 N)
  obtain ⟨S,hs,hf,hcard⟩ := Nat.sSup_mem nonempty bound
  exact ⟨S,hs,hf,hcard⟩

/-- The threshold in the formal definition agrees with the usual mixed coloring threshold. -/
theorem valid_coloring_iff {k r N : ℕ} (hk : 2 ≤ k) (hr : 0 < r) :
    HasValidColoring k r N ↔ N - Set.IsAPOfLengthFree.maxCard k N < r := by
  classical
  let I := Icc 1 N
  have cardI : I.card = N := Nat.card_Icc 1 N
  constructor
  · rintro ⟨c,free,inj⟩
    let S := I.filter (fun x => c x = none)
    let U := I \ S
    have sub : S ⊆ I := filter_subset ..
    have holes : U.card = N-S.card := (card_sdiff_of_subset sub).trans (by rw [cardI])
    have notnone {x : ℕ} (hx : x ∈ U) : c x ≠ none := by
      obtain ⟨inside,absent⟩ := mem_sdiff.1 hx
      exact fun eq => absent (mem_filter.2 ⟨inside,eq⟩)
    have bound : U.card ≤ ((univ : Finset (Fin (r-1))).image some).card := by
      apply card_le_card_of_injOn c
      · intro x hx
        cases eq : c x with
        | none => exact (notnone hx eq).elim
        | some j => simp
      · intro x hx y hy eq
        exact inj x (mem_sdiff.1 hx).1 y (mem_sdiff.1 hy).1 (notnone hx) eq
    have size : S.card ≤ Set.IsAPOfLengthFree.maxCard k N := by
      apply le_csSup
      · refine ⟨N, ?_⟩
        rintro _ ⟨T, hT, _, rfl⟩
        exact (card_mono hT).trans_eq cardI
      · exact ⟨S,sub,free,rfl⟩
    have hi : U.card ≤ r-1 := bound.trans (card_image_le.trans_eq (by simp))
    omega
  · intro h
    obtain ⟨S,sub,free,hcard⟩ := extremum_owned (N:=N) hk
    let U := I \ S
    have hu : U.card = N-S.card := (card_sdiff_of_subset sub).trans (by rw [cardI])
    have he : Fintype.card U ≤ r-1 := by rw [Fintype.card_coe]; omega
    let e : U → Fin (r-1) := fun x => ((Fintype.equivFin U) x).castLE he
    have einj : Function.Injective e := by
      intro x y eq
      apply (Fintype.equivFin U).injective
      exact Fin.castLE_injective he eq
    let c : ℕ → Option (Fin (r-1)) := fun x => if hx : x ∈ U then some (e ⟨x,hx⟩) else none
    have fiber : I.filter (fun x => c x = none) = S := by
      ext x
      by_cases hs : x ∈ S
      · have hu : x ∉ U := fun hu => (mem_sdiff.1 hu).2 hs
        have hi : x ∈ I := sub hs
        simp [hs,mem_filter,c,hu,hi]
      · by_cases hi : x ∈ I
        · have hu : x ∈ U := mem_sdiff.2 ⟨hi,hs⟩
          simp [hs,mem_filter,c,hu]
        · simp [hs,mem_filter,hi]
    refine ⟨c,?_,?_⟩
    · change (↑(I.filter _) : Set ℕ).IsAPOfLengthFree k
      rwa [fiber]
    · intro x hx y hy non eq
      by_cases xu : x ∈ U
      · by_cases yu : y ∈ U
        · simp only [c,dif_pos xu,dif_pos yu,Option.some.injEq] at eq
          exact congrArg Subtype.val (einj eq)
        · simp [c,xu,yu] at eq
      · simp [c,xu] at non

theorem W_eq_coloring_threshold {k r : ℕ} (hk : 2 ≤ k) (hr : 0 < r) :
    W k r = sInf {N : ℕ | ¬ HasValidColoring k r N} := by
  unfold W
  congr 1
  ext N
  simp [valid_coloring_iff hk hr]

private theorem blocks_suffice {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    r ≤ k*r - Set.IsAPOfLengthFree.maxCard k (k*r) := by
  have hb := Erdos142Diagonal.blocks_upper (N := k*r) hk
  change Set.IsAPOfLengthFree.maxCard k (k*r) ≤ k*r - (k*r)/k at hb
  have hp : 0 < k := by omega
  rw [Nat.mul_div_cancel_left r hp] at hb
  have hr : r ≤ k*r := by simpa using Nat.mul_le_mul_right r (show 1 ≤ k by omega)
  omega

theorem mixed_upper {k : ℕ} (hk : 2 ≤ k) (r : ℕ) : W k r ≤ k*r :=
  Nat.sInf_le (s := {N : ℕ | r ≤ N - Set.IsAPOfLengthFree.maxCard k N}) (blocks_suffice hk r)

private theorem mixed_hit {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    r ≤ W k r - Set.IsAPOfLengthFree.maxCard k (W k r) :=
  Nat.sInf_mem (s := {N : ℕ | r ≤ N - Set.IsAPOfLengthFree.maxCard k N})
    ⟨k*r, blocks_suffice hk r⟩

theorem prime_diagonal_lower {p : ℕ} (hp : p.Prime) :
    (p-1)*p + 1 ≤ W p p := by
  by_contra! h
  have bound : W p p ≤ (p-1)*p := by omega
  have exactR := Erdos142Diagonal.exact_below_minFac hp.two_le (by simpa [hp.minFac_eq] using bound)
  change Set.IsAPOfLengthFree.maxCard p (W p p) = W p p - W p p / p at exactR
  have hit := mixed_hit hp.two_le p
  rw [exactR] at hit
  have small := Nat.div_le_div_right (c := p) bound
  rw [Nat.mul_div_cancel _ hp.pos] at small
  have := Nat.div_le_self (W p p) p
  have := hp.two_le
  omega

private lemma omitted {k : ℕ} (hk : 2 ≤ k) {S : Finset ℕ} (hf : (S : Set ℕ).IsAPOfLengthFree k)
    (a d : ℕ) (hd : 0 < d) : ∃ i < k, a + i*d ∉ S := by
  by_contra! all
  let T := (range k).image fun i => a+i*d
  have inj : Function.Injective (fun i : ℕ => a+i*d) := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  have card : T.card = k := by simp [T,card_image_of_injective _ inj]
  have sub : (T : Set ℕ) ⊆ S := by
    rintro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.1 hx
    exact all i (mem_range.1 hi)
  have ap : (T : Set ℕ).IsAPOfLength k := by
    refine ⟨a,d,by simp [card],?_⟩
    ext x
    simp [T]
  obtain le : k ≤ 1 := by exact_mod_cast hf _ sub ap
  omega

/-- A row of r−1 full blocks and one extra point forces r holes once r≥k. -/
theorem mixed_upper_one_extra {k r : ℕ} (hk : 2 ≤ k) (hr : k ≤ r) :
    W k r ≤ (r-1)*k+1 := by
  classical
  let N := (r-1)*k+1
  obtain ⟨S,hs,hf,hcard⟩ := extremum_owned (N:=N) hk
  obtain ⟨j,hj,miss⟩ := omitted hk hf 1 k (by omega)
  let x := 1+j*k
  let U := Icc 1 N \ S
  have xpos : x ∈ U := by
    refine mem_sdiff.2 ⟨mem_Icc.2 ⟨by dsimp [x]; omega,?_⟩,miss⟩
    have ij := Nat.mul_le_mul_right k (show j ≤ r-1 by omega)
    dsimp [x,N]; omega
  let b (i : Fin (r-1)) := 1+i.val*k+(if i.val < j then 0 else 1)
  choose v hv missed using fun i => omitted hk hf (b i) 1 (by decide)
  let z (i : Fin (r-1)) := b i + v i
  have increase : ∀ i l : Fin (r-1), i < l → z i < z l := by
    intro i l il
    have mult := Nat.mul_le_mul_right k (show i.val+1 ≤ l.val from il)
    rw [Nat.add_mul,one_mul] at mult
    have := hv i
    dsimp [z,b]; split <;> split <;> omega
  have count : (univ : Finset (Fin (r-1))).card ≤ (U.erase x).card := by
    apply card_le_card_of_injOn z _ (StrictMono.injective increase).injOn
    intro i _
    have zi : z i ∉ S := by simpa [z] using missed i
    have last := Nat.mul_le_mul_right k (show i.val+1 ≤ r-1 from i.isLt)
    rw [Nat.add_mul,one_mul] at last
    have vi := hv i
    refine mem_erase.2 ⟨?_,mem_sdiff.2 ⟨mem_Icc.2 ⟨?_,?_⟩,zi⟩⟩
    · dsimp [z,b,x]; split
      · rename_i ij
        have mult := Nat.mul_le_mul_right k (show i.val+1 ≤ j from ij)
        rw [Nat.add_mul,one_mul] at mult; omega
      · rename_i ji
        have mult := Nat.mul_le_mul_right k (show j ≤ i.val by omega)
        omega
    · dsimp [z,b]; omega
    · dsimp [z,b,N]; split <;> omega
  have cardU : U.card = N - Set.IsAPOfLengthFree.maxCard k N := by
    rw [← hcard]; exact (card_sdiff_of_subset hs).trans (by rw [Nat.card_Icc]; omega)
  rw [card_erase_of_mem xpos] at count
  simp only [card_univ,Fintype.card_fin] at count
  exact Nat.sInf_le (s := {n : ℕ | r ≤ n - Set.IsAPOfLengthFree.maxCard k n})
    (show r ≤ N - Set.IsAPOfLengthFree.maxCard k N by omega)

theorem prime_diagonal_exact {p : ℕ} (hp : p.Prime) : W p p = (p-1)*p+1 :=
  le_antisymm (mixed_upper_one_extra hp.two_le le_rfl) (prime_diagonal_lower hp)

/-- The diagonal increment is at least 2k at every k immediately preceding a prime. -/
theorem diagonal_double_before_prime {k : ℕ} (hk : 2 ≤ k) (hp : (k+1).Prime) :
    W k k + 2*k ≤ W (k+1) (k+1) := by
  rw [prime_diagonal_exact hp]
  have hi := mixed_upper_one_extra hk le_rfl
  have h : k-1+1=k := by omega
  have eq := congrArg (· * k) h
  change (k-1+1)*k=k*k at eq
  rw [Nat.add_mul,one_mul] at eq
  simp only [Nat.add_sub_cancel] at *
  nlinarith

private theorem telescope {a b : ℕ} {f : ℕ → ℤ} {c d : ℤ} (hab : a ≤ b)
    (h : ∀ k, a ≤ k → k < b → 2*f (k+1) ≤ 2*f k + c*(2*(k:ℤ)) + d) :
    2*f b ≤ 2*f a + c*((b:ℤ)*((b:ℤ)-1) - (a:ℤ)*((a:ℤ)-1)) + d*((b:ℤ)-(a:ℤ)) := by
  have aux : ∀ n, a ≤ n → n ≤ b →
      2*f n ≤ 2*f a + c*((n:ℤ)*((n:ℤ)-1) - (a:ℤ)*((a:ℤ)-1)) + d*((n:ℤ)-(a:ℤ)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      intro hnb
      have prev := ih (by omega)
      have step := h n hn (by omega)
      push_cast
      linear_combination (norm := ring_nf) prev + step
      exact le_rfl
  exact aux b hab le_rfl

private theorem lower_int {p : ℕ} (hp : p.Prime) :
    ((p:ℤ)-1)*p + 1 ≤ (W p p : ℤ) := by
  have h := prime_diagonal_lower hp
  have hp1 : 1 ≤ p := hp.one_le
  have hcast : (↑(p-1):ℤ)*p+1 ≤ (W p p:ℤ) := by exact_mod_cast h
  simpa [Nat.cast_sub hp1] using hcast

/-- Every prime row p≥11 has a horizontal increment exceeding k by more than (p−5)/2. -/
theorem horizontal_large_excess {p : ℕ} (hp : p.Prime) (hlarge : 11 ≤ p) :
    ∃ k, 3 ≤ k ∧ k < p ∧ 2*(W k p + k) + p < 2*W (k+1) p + 5 := by
  by_contra! fail
  have ht := telescope (a:=3) (b:=p) (f:=fun n => (W n p : ℤ)) (c:=1) (d:=(p:ℤ)-5) (by omega)
    (by intro k hk hkp; have f := fail k hk hkp; omega)
  have hi : (W 3 p:ℤ) ≤ 3*p := by exact_mod_cast mixed_upper (k:=3) (by decide) p
  have lo := lower_int hp
  norm_num at ht
  nlinarith

theorem horizontal_large_excess_nat {p : ℕ} (hp : p.Prime) (hlarge : 11 ≤ p) :
    ∃ k, 3 ≤ k ∧ k < p ∧ W k p + k + (p-3)/2 ≤ W (k+1) p := by
  obtain ⟨k,hk,hkp,high⟩ := horizontal_large_excess hp hlarge
  obtain ⟨j, hj⟩ := hp.odd_of_ne_two (by omega)
  exact ⟨k,hk,hkp,by omega⟩

/-- On every diagonal tail there is an adjacent increment of at least twice its length. -/
theorem diagonal_double_on_interval {a p : ℕ} (ha : 3 ≤ a) (hp : p.Prime) (hap : 2*a < p) :
    ∃ k, a ≤ k ∧ k < p ∧ W k k + 2*k ≤ W (k+1) (k+1) := by
  by_contra! fail
  have ht := telescope (a:=a) (b:=p) (f:=fun n => (W n n:ℤ)) (c:=2) (d:=-2) (by omega)
    (by intro k hk hkp; have f := fail k hk hkp; omega)
  have hi : (W a a:ℤ) ≤ a*a := by exact_mod_cast mixed_upper (k:=a) (by omega) a
  have lo := lower_int hp
  nlinarith

theorem diagonal_double_unbounded (K : ℕ) :
    ∃ k, K ≤ k ∧ 3 ≤ k ∧ W k k + 2*k ≤ W (k+1) (k+1) := by
  obtain ⟨p,hb,hp⟩ := Nat.exists_infinite_primes (2*max K 3 + 1)
  obtain ⟨k,hk,_,h⟩ := diagonal_double_on_interval (a:=max K 3) (p:=p) (by omega) hp (by omega)
  exact ⟨k, by omega, by omega,h⟩



/-- Relative horizontal increments approach twice k along arbitrarily large lengths. -/
theorem horizontal_near_double (K M : ℕ) (hM : 0 < M) :
    ∃ p k, p.Prime ∧ K ≤ k ∧ 3 ≤ k ∧ k < p ∧
      M*W k p + (2*M-1)*k ≤ M*W (k+1) p := by
  let a := max 3 K
  obtain ⟨p,hpbound,hp⟩ := Nat.exists_infinite_primes (2*M*a + a + 2)
  have hapos : 3 ≤ a := Nat.le_max_left ..
  have hKm : K ≤ a := Nat.le_max_right ..
  by_contra! fail
  have ht := telescope (a:=a) (b:=p) (f:=fun n => (M:ℤ)*(W n p:ℤ)) (c:=2*(M:ℤ)-1) (d:=0)
    (by omega) (by
    intro k hk hkp
    have f := fail p k hp (by omega) (by omega) hkp
    have hM2 : 1 ≤ 2*M := by omega
    have fc : (M:ℤ)*W (k+1) p < (M:ℤ)*W k p + (2*(M:ℤ)-1)*k := by
      have cf : (M:ℤ)*W (k+1) p < (M:ℤ)*W k p + ((2*M-1:ℕ):ℤ)*k := by exact_mod_cast f
      simpa [Nat.cast_sub hM2] using cf
    linear_combination 2*fc)
  have hi : (W a p:ℤ) ≤ a*p := by exact_mod_cast mixed_upper (k:=a) (by omega) p
  have lo := lower_int hp
  have M0 : 0 ≤ (M:ℤ) := by positivity
  have him := mul_le_mul_of_nonneg_left hi M0
  have lom := mul_le_mul_of_nonneg_left lo M0
  have bp : 2*(M:ℤ)*a + a + 2 ≤ (p:ℤ) := by exact_mod_cast hpbound
  have large : 0 ≤ (p:ℤ)*(p-1-2*M*a) := mul_nonneg (by positivity) (by omega)
  have positive : 0 ≤ (2*(M:ℤ)-1) * ((a:ℤ)*((a:ℤ)-1)) := by
    apply mul_nonneg (by omega); exact mul_nonneg (by positivity) (by omega)
  nlinarith
end MixedIncrement

#print axioms MixedIncrement.valid_coloring_iff
#print axioms MixedIncrement.W_eq_coloring_threshold
#print axioms MixedIncrement.mixed_upper
#print axioms MixedIncrement.prime_diagonal_lower
#print axioms MixedIncrement.mixed_upper_one_extra
#print axioms MixedIncrement.prime_diagonal_exact
#print axioms MixedIncrement.diagonal_double_before_prime
#print axioms MixedIncrement.horizontal_large_excess
#print axioms MixedIncrement.horizontal_large_excess_nat
#print axioms MixedIncrement.horizontal_near_double
#print axioms MixedIncrement.diagonal_double_on_interval
#print axioms MixedIncrement.diagonal_double_unbounded
