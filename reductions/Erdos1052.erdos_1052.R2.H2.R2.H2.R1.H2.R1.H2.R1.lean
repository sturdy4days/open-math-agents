import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1

/-! An auxiliary prime in the class seven modulo twenty-four either occurs below a
named branch of the fork or lies outside both downward closures. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1
open Finset

/-- Every sufficiently large completion contains a uniformly bounded prime in
the prescribed residue class outside any five named integers. -/
def H1 : Prop :=
  ∀c : ℕ, Odd c → ∃N : ℕ, ∀a : ℕ, ∀S : Finset ℕ, N<a → 0<a →
    (∀s∈S,s.Prime ∧ ¬s∣2^a*c) →
    ((∏s∈(2^a*c).primeFactors, (1+s^(2^a*c).factorization s))*(∏s∈S, (1+s)) =
      (2*(2^a*c))*∏s∈S,s) →
    ∀t q p r w : ℕ, ∃v∈S, v≤N ∧ v.Prime ∧ v%24=7 ∧
      max c (∏s∈c.primeFactors, (1+s^c.factorization s))<v ∧
      (∀j : ℕ, ¬v∣2^j+1) ∧ v∉({t,q,p,r,w}:Finset ℕ) ∧
      ∃z∈S,v<z ∧ v∣1+z ∧ ∀s∈S,v∣1+s → s=z

def H2 : Prop :=
  ∀ c v : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    v.Prime → v%24=7 →
    max c (∏s∈c.primeFactors, (1+s^c.factorization s))<v →
    (∀ j : ℕ, ¬v∣2^j+1) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ t q p r w : ℕ, t ∈ S → q ∈ S → p ∈ S → r ∈ S →
      w.Prime → w ≠ 2 → p ≠ r → w ≠ q → p < q → r < q → q < t →
      ¬ q ∣ 2 ^ a + 1 → ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase t, ¬ q ∣ 1 + s) →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      (w ∣ c ∨ w ∈ S) → q * w ∣ 1 + t → p * r ∣ 1 + q →
      v∈S → v∉({t,q,p,r,w}:Finset ℕ) →
      (∃ z∈S, v<z ∧ v∣1+z ∧ ∀s∈S, v∣1+s → s=z) →
      (Relation.ReflTransGen (fun x y : ℕ => x∈S ∧ y∈S ∧ y<x ∧ y∣1+x) p v ∨
        Relation.ReflTransGen (fun x y : ℕ => x∈S ∧ y∈S ∧ y<x ∧ y∣1+x) r v) → min p r ≤ B

def H3 : Prop :=
  ∀ c v : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    v.Prime → v%24=7 →
    max c (∏s∈c.primeFactors, (1+s^c.factorization s))<v →
    (∀ j : ℕ, ¬v∣2^j+1) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ t q p r w : ℕ, t ∈ S → q ∈ S → p ∈ S → r ∈ S →
      w.Prime → w ≠ 2 → p ≠ r → w ≠ q → p < q → r < q → q < t →
      ¬ q ∣ 2 ^ a + 1 → ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase t, ¬ q ∣ 1 + s) →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      (w ∣ c ∨ w ∈ S) → q * w ∣ 1 + t → p * r ∣ 1 + q →
      v∈S → v∉({t,q,p,r,w}:Finset ℕ) →
      (∃ z∈S, v<z ∧ v∣1+z ∧ ∀s∈S, v∣1+s → s=z) →
      ((¬Relation.ReflTransGen (fun x y : ℕ => x∈S ∧ y∈S ∧ y<x ∧ y∣1+x) p v) ∧
        ¬Relation.ReflTransGen (fun x y : ℕ => x∈S ∧ y∈S ∧ y<x ∧ y∣1+x) r v) → min p r ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1.H2 := by
  classical
  intro force h1 h2 c hc powerful
  let sig := fun n : ℕ => ∏s∈n.primeFactors, (1+s^n.factorization s)
  let L := max c (sig c)
  obtain ⟨N,window⟩ := force c hc
  let A := (range (N+1)).filter (fun v=>v.Prime ∧ v%24=7 ∧ L<v ∧ ∀j:ℕ,¬v∣2^j+1)
  have cert (v : ℕ) (mem : v∈A) : v.Prime ∧ v%24=7 ∧ L<v ∧ ∀j:ℕ,¬v∣2^j+1 := (mem_filter.mp mem).2
  let B₁ (v : ℕ) (mem : v∈A) := h1 c v hc powerful (cert v mem).1 (cert v mem).2.1
    (cert v mem).2.2.1 (cert v mem).2.2.2
  let B₂ (v : ℕ) (mem : v∈A) := h2 c v hc powerful (cert v mem).1 (cert v mem).2.1
    (cert v mem).2.2.1 (cert v mem).2.2.2
  let chosen := fun v=>if m:v∈A then max (B₁ v m).choose (B₂ v m).choose else 0
  let U := (range (N+1)).sup (fun a => sig (2^a*c))
  refine ⟨max U (A.sup chosen),?_⟩
  intro a S b u ha size sub pr bal t q p r w ht hq hp hr pw oddw distinct wq pq rq qt
      nqb npb nrb soleQ solePR handle qw prq
  by_cases small : a≤N
  · have up : p ≤ sig (2^a*c) := (mem_Icc.mp (sub hp)).2
    have z : sig (2^a*c)≤U := le_sup (f:=fun a=>sig (2^a*c))
      (mem_range.mpr (Nat.lt_succ_of_le small) : a∈range (N+1))
    exact (min_le_left p r).trans (up.trans (z.trans (le_max_left ..)))
  obtain ⟨v,hv,upper,vp,seven,lo,binary,avoid,sd⟩ :=
    window a S (Nat.lt_of_not_ge small) (lt_of_lt_of_le (by decide : 0<5) ha) pr bal t q p r w
  have hm : v∈A := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le upper),vp,seven,lo,binary⟩
  have bd : max (B₁ v hm).choose (B₂ v hm).choose ≤ A.sup chosen := by
    have pick : chosen v = max (B₁ v hm).choose (B₂ v hm).choose := dif_pos hm
    rw [←pick]
    exact le_sup (f:=chosen) hm
  let down := fun x y : ℕ => x∈S ∧ y∈S ∧ y<x ∧ y∣1+x
  by_cases h : Relation.ReflTransGen down p v ∨ Relation.ReflTransGen down r v
  · have hit := (B₁ v hm).choose_spec a S ha size sub pr bal t q p r w ht hq hp hr pw oddw
      distinct wq pq rq qt nqb npb nrb soleQ solePR handle qw prq hv avoid sd h
    exact hit.trans ((le_max_left ..).trans (bd.trans (le_max_right ..)))
  · have miss := (B₂ v hm).choose_spec a S ha size sub pr bal t q p r w ht hq hp hr pw oddw
      distinct wq pq rq qt nqb npb nrb soleQ solePR handle qw prq hv avoid sd (not_or.mp h)
    exact miss.trans ((le_max_right ..).trans (bd.trans (le_max_right ..)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1
