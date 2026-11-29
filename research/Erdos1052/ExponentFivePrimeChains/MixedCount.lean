import Mixed35
import MixedPartition
import FiniteCharge
import ActualCompression

/-! A uniform reduction of the entire mixed-shift count to two proper support
statistics. Unlimited ordinary unary links are allowed between counted links. -/
namespace FiveCount
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private theorem generic (P : Finset ℕ) (pr : ∀p∈P,p.Prime ∧ p≠2) (n3 : 3∉P)
    (own : ∀r∈P, ∀p∈P, ∀q∈P,r∣p+1 → r∣q+1 → p=q)
    (cover : ∀p∈P, permitted P p ∨ Even (width p) ∨ (counted p ∧ 5≤width p) ∨
      mers p ∨ 3∣p+1 ∨ 2≤arity P p)
    (leaves : ∀p∈P, ¬3∣p+1 → arity P p=0 → mers p) :
    (P.filter counted).card ≤ 7*(P.filter (fun p=>counted p ∧ 5≤width p)).card+
      14*(P.filter mers).card+7*(P.filter (fun p=>Even (width p))).card+
      14*(P.filter (fun p=>3∣p+1)).card+14 := by
  classical
  let G := P.filter (fun p=>permitted P p ∧ 7<child p)
  let F := G.filter counted
  let B := P.filter (fun p=>permitted P p ∧ child p≤7)
  have childDiv (p : ℕ) : child p∣p+1 := (child_eq p) ▸ dvd_mul_left _ _
  have inj (x y : ℕ) (hx:x∈P) (hy:y∈P) (allow:permitted P x) (same:child x=child y) : x=y :=
    own (child x) allow.2 x hx y hy (childDiv x) (same ▸ childDiv y)
  have rare : B.card≤2 := by
    have sub : B.image child ⊆ ({5,7}:Finset ℕ) := by
      intro q h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      obtain ⟨_,is,low⟩ := mem_filter.mp hp
      have prime := (pr _ is.2).1
      have n2 := (pr _ is.2).2
      have nthree : child p≠3 := fun e=>n3 (e ▸ is.2)
      generalize he : child p=q at *
      interval_cases q <;> norm_num at *
    have b := card_le_card sub
    rwa [card_image_of_injOn (fun x hx y hy eq=>inj x y (mem_filter.mp hx).1 (mem_filter.mp hy).1 (mem_filter.mp hx).2.1 eq),
      show ({5,7}:Finset ℕ).card=2 by decide] at b
  have rules (p : ℕ) (mem : p∈G) :
      Mixed35.potential (child p)+(if width p=3 then 1 else 0)≤Mixed35.potential p := by
    obtain ⟨pm,pn,cl⟩ := mem_filter.mp mem
    have gap : 7<p := by
      have h := child_eq p
      rcases pn.1 with eq|eq <;> rw [eq] at h <;> norm_num at h <;> omega
    exact Mixed35.step (pr p pm).1 (pr _ pn.2).1 gap cl pn.1 (child_eq p)
  have cap := FiniteCharge.matched_charge P G child F Mixed35.potential 6
    (filter_subset _ _) (fun _ h=>(mem_filter.mp h).2.1.2)
    (fun x hx y hy eq=>inj x y (mem_filter.mp hx).1 (mem_filter.mp hy).1 (mem_filter.mp hx).2.1 eq)
    (filter_subset _ _) (fun p h=>by have := rules p h;omega)
    (fun p h=>by
      obtain ⟨pm,c⟩ := mem_filter.mp h
      have w := (mem_filter.mp pm).2.1.1
      have v2 : 2≤width p := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+p≠0)).mp
        (show 2^2∣1+p by simpa [Nat.add_comm] using c.1)
      have w3 : width p=3 := by omega
      have lim := rules p pm
      rw [if_pos w3] at lim
      omega)
    (fun p _=>Mixed35.bounded p)
  have total : (P.filter counted).card ≤F.card+(P.card-G.card) := by
    have out : P.filter counted ⊆ F ∪ (P\G) := by
      intro p h
      by_cases hg : p∈G
      · exact mem_union_left _ (mem_filter.mpr ⟨hg,(mem_filter.mp h).2⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp h).1,hg⟩)
    have sum := (card_le_card out).trans (card_union_le _ _)
    rwa [card_sdiff_of_subset (filter_subset _ _)] at sum
  have leafCard := branches_le_leaves P own
  have lcover (p : ℕ) (pm:p∈P) : (if arity P p=0 then 1 else 0 : ℕ) ≤
      (if mers p then 1 else 0)+(if 3∣p+1 then 1 else 0) := by
    by_cases l : arity P p=0
    · rw [if_pos l]
      by_cases d : 3∣p+1
      · rw [if_pos d];omega
      · rw [if_pos (leaves p pm d l)];omega
    · simp [l]
  have rest (p : ℕ) (pm:p∈P) : (if ¬(permitted P p ∧ 7<child p) then 1 else 0 : ℕ) ≤
      (if permitted P p ∧ child p≤7 then 1 else 0)+(if Even (width p) then 1 else 0)+
      (if counted p ∧ 5≤width p then 1 else 0)+(if mers p then 1 else 0)+
      (if 3∣p+1 then 1 else 0)+(if 2≤arity P p then 1 else 0) := by
    by_cases miss : ¬(permitted P p ∧ 7<child p)
    · rw [if_pos miss]
      rcases cover p pm with g|e|h|m|d|f
      · have sm : child p≤7 := by by_contra! b;exact miss ⟨g,b⟩
        rw [if_pos ⟨g,sm⟩];omega
      · rw [if_pos e];omega
      · rw [if_pos h];omega
      · rw [if_pos m];omega
      · rw [if_pos d];omega
      · rw [if_pos f];omega
    · simp [miss]
  have nc := card_filter_add_card_filter_not (s:=P) (fun p=>permitted P p ∧ 7<child p)
  have one := sum_le_sum lcover
  have two := sum_le_sum rest
  simp only [sum_add_distrib,sum_boole,Nat.cast_id] at one two
  dsimp only [G] at nc total cap
  dsimp only [B] at rare
  change (P.filter (fun p=>counted p)).card≤F.card+_ at total
  change (P.filter (fun p=>counted p)).card≤7*(P.filter (fun p=>counted p ∧ 5≤width p)).card+
    14*(P.filter (fun p=>mers p)).card+7*(P.filter (fun p=>Even (width p))).card+
    14*(P.filter (fun p=>3∣p+1)).card+14
  omega

theorem mixed_statistics {n:ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (u : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (five : n.factorization 3=5) :
    ((n.primeFactors.erase 3).filter counted).card+28*((2^(padicValNat 2 n)+1).factorization 3)
      ≤7*((support n).filter (fun p=>counted p ∧ 5≤width p)).card+
       14*((support n).filter mers).card+154 := by
  let P := support n
  let a := n.factorization 2
  obtain ⟨ha,pr,bal,e⟩ := data unit u five
  have prS (p) (hp:p∈P) : p.Prime ∧ p≠2 :=
    ⟨(pr p hp).1,ne_of_mem_erase (mem_filter.mp hp).1⟩
  have no3 : 3∉P := fun h=>(mem_filter.mp h).2 (by simp)
  have eq : (2^a+1)*244*(∏p∈P,(p+1))=2^(a+1)*243*(∏p∈P,p) := by
    simpa only [Nat.add_comm 1] using e
  obtain ⟨cl,_,uniq,_,_,sq,_,_⟩ := facts (N:=({3}:Finset ℕ)) prS
    (fun q pq d => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_three).mp
      (pq.dvd_of_dvd_pow (show q∣3^5 from d)))) eq
  have close (r) (rp:r.Prime) (r2:r≠2) (r3:r≠3) := cl r rp r2 (by simpa using r3)
  have square (r) (rp:r.Prime) (r2:r≠2) (r3:r≠3) := sq r rp r2 (by simpa using r3)
  have own (r) (hr:r∈P) := uniq r (prS r hr).1 (prS r hr).2
    (by intro h;exact no3 ((mem_singleton.mp h) ▸ hr))
  have lc (p : ℕ) (pm:p∈P) (clean:¬3∣p+1) (empty:arity P p=0) : mers p := by
    by_contra h
    obtain ⟨bad,depth⟩ := clean_leaf prS no3 close pm clean empty
    apply bad ⟨?_,h⟩
    have dvd := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+p≠0)).mpr
      (show 2≤width p by omega)
    simpa [Nat.add_comm] using dvd
  have pack := generic P prS no3 own (fun p pm=>mixed_partition close square pm) lc
  have even := even_budget ha pr bal
  have donors := FixedCore.ParityLedger.shift_capacity ha (by decide : Odd 243) bal pr (by decide : 3≠2)
  have e5 : (243:ℕ).factorization 3=5 := by
    change (3^5:ℕ).factorization 3=5
    rw [Nat.prime_three.factorization_pow,Finsupp.single_eq_same]
  rw [if_pos (by decide : 3∣243),e5] at donors
  dsimp only [FixedCore.ParityLedger.rootUse] at donors
  have dcard := SuccessorLedger.count_two_mod_three_le P
  have dass : P.filter (fun p=>p%3=2)=P.filter (fun p=>3∣p+1) :=
    filter_congr (fun p _=>by omega)
  rw [dass] at dcard
  rw [←counted_support_eq,←Nat.factorization_def n Nat.prime_two]
  change (P.filter counted).card+28*((2^a+1).factorization 3)≤
    7*(P.filter (fun p=>counted p ∧ 5≤width p)).card+14*(P.filter mers).card+154
  change (P.filter (fun p=>Even (width p))).card + 2*(2^a+1).factorization 3≤10 at even
  change (2^a+1).factorization 3+_+(∑p∈P,(1+p).factorization 3)≤5 at donors
  omega

#print axioms mixed_statistics
end FiveCount
