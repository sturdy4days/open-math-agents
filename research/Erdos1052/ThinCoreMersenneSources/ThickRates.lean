import TernaryDonor
import PrimeBudget

/-! Quantitative estimates for the exact simple Mersenne count in reduction 42328. -/
namespace ThickLedger
open Finset

theorem ordered_budget {n : ℕ} {S : Finset ℕ} (un : Erdos1052.IsUnitaryPerfect n) (hs : Core n S) :
    (∑j∈range (pure n S).card,Nat.nth Nat.Prime j)+S.card+(others n S).card≤padicValNat 2 n+1 := by
  have order:=PrimeDensity.initial_prime_sum_le (exps n S) (fun _=>exp_prime)
  rw [exp_card] at order
  have b:=exp_budget un hs
  omega

theorem square_budget {n : ℕ} {S : Finset ℕ} (un : Erdos1052.IsUnitaryPerfect n)
    (hs : Core n S) (three:3∣n) (out:3∉S) :
    (pure n S).card^2+S.card+(others n S).card≤padicValNat 2 n := by
  have e:=(card_pos.mpr (show (exps n S).Nonempty from ⟨2,two_member un three out⟩))
  rw [exp_card] at e
  obtain ⟨k,m⟩:=Nat.exists_eq_succ_of_ne_zero e.ne'
  have init:=PrimeBudget.ordered_square k
  have b:=ordered_budget un hs
  rw [m] at b ⊢
  simp only [Nat.succ_eq_add_one] at b ⊢
  omega

theorem at_residual {n B:ℕ} {S:Finset ℕ} (enough : (∑e∈exps n S,e)≤B) :
    ((pure n S).card:ℝ)^2*Real.log B≤128*(B:ℝ) := by
  have m:=PrimeBudget.finite_exponent_count (exps n S) (fun _=>exp_prime) enough
  rwa [exp_card] at m

theorem registered_rate {n:ℕ} {S:Finset ℕ} (un:Erdos1052.IsUnitaryPerfect n)
    (hs:Core n S) (three:3∣n) (out:3∉S) (binary:Even (padicValNat 2 n))
    (parity:∀z∈S,z%3=2 → Even (n.factorization z)) :
    let a := padicValNat 2 n
    let M := (pure n S).card
    M^2+S.card+1≤a ∧
    ((M:ℝ)^2 * Real.log ((a-S.card:ℕ):ℝ) ≤ 128*((a-S.card:ℕ):ℝ)) ∧
    (M:ℝ)^2 * Real.log a ≤ 128*(a:ℝ) := by
  dsimp only
  obtain ⟨q,hq,_⟩:=three_donor un hs three binary parity
  have nz:=card_pos.mpr (show (others n S).Nonempty from ⟨q,hq⟩)
  have c:=square_budget un hs three out
  have b:=exp_budget un hs
  exact ⟨by omega,at_residual (n:=n) (S:=S) (B:=padicValNat 2 n-S.card) (by omega),
    at_residual (n:=n) (S:=S) (B:=padicValNat 2 n) (by omega)⟩

theorem from_extension {n:ℕ} {S:Finset ℕ} (un:Erdos1052.IsUnitaryPerfect n)
    (hs:Core n S) (sep:∀z∈S,128≤z ∧ S.card+3≤z)
    (mass : ∏z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (binary:4∣padicValNat 2 n) (three:3∣n)
    (ext : ∀N:Finset ℕ,S⊆N → (∀z∈N,z.Prime ∧ 128≤z ∧ N.card+3≤z) →
      (∏z∈N,(((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))) ≤ 2101/2097) →
      (∃z∈N,z∣2^(padicValNat 2 n)+1 ∧ z%3=2) ∧ ∀z∈N,z%3=2 → Even (n.factorization z)) :
    let a := padicValNat 2 n
    let M := (((n.primeFactors.erase 2) \ S).filter (fun p=>p+1=2^(p+1).factorization 2)).card
    M^2+S.card+1≤a ∧
    ((M:ℝ)^2 * Real.log ((a-S.card:ℕ):ℝ) ≤ 128*((a-S.card:ℕ):ℝ)) ∧
    (M:ℝ)^2 * Real.log a ≤ 128*(a:ℝ) := by
  have parity:=(ext S (by rfl) (fun z h=>⟨((hs z).mp h).1,sep z h⟩) mass).2
  have out : 3∉S := fun h=>(by have := (sep 3 h).1;omega : False)
  have even : Even (padicValNat 2 n) := even_iff_two_dvd.mpr ((by decide : 2∣4).trans binary)
  exact registered_rate un hs three out even parity

#print axioms from_extension
end ThickLedger
