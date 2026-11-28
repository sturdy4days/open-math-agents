import CubeCounts

/-!
# A lower bound on any even counterexample to A123365

The bound combines the minimum prime product with the full multiplicity of two.
-/

namespace CubeCounts

open OMA.S_oeis_a123365

private def smallOdd : Finset ℕ := {5,11,17,23,29,41,47,53,59}
private def weight (q : ℕ) : ℚ := if q∈smallOdd then q/71 else 1

private theorem odd_list {q : ℕ} (prime : q.Prime) (rem : q%3=2) (ne : q≠2) (lt : q<71) :
    q∈smallOdd := by
  have check : ∀ j : Fin 71, j.val.Prime → j.val%3=2 → j.val≠2 → j.val∈smallOdd := by decide +kernel
  exact check ⟨q,lt⟩ prime rem ne

private theorem least_odd_product (S : Finset ℕ) (size : 10 ≤ S.card)
    (conds : ∀ p∈S, p.Prime ∧ p%3=2 ∧ p≠2) :
    266812019116555 ≤ ∏ p∈S,p := by
  have nonneg (p : ℕ) : 0 ≤ weight p := by unfold weight; split <;> positivity
  let T := S∩smallOdd
  have full : (∏ p∈smallOdd, weight p) ≤ ∏ p∈T,weight p := by
    apply Finset.prod_le_prod_of_subset_of_le_one Finset.inter_subset_right (fun p _ => nonneg p)
    intro p hp _
    have all : ∀ p∈smallOdd, weight p≤1 := by decide +kernel
    exact all p hp
  have neutral : (∏ p∈T,weight p) = ∏ p∈S,weight p := by
    apply Finset.prod_subset Finset.inter_subset_left
    intro p hp absent
    have ex : p∉smallOdd := fun m => absent (Finset.mem_inter.mpr ⟨hp,m⟩)
    simp [weight,ex]
  have bound (p : ℕ) (hp : p∈S) : 71*weight p ≤ (p:ℚ) := by
    by_cases sm : p∈smallOdd
    · rw [weight,if_pos sm]; linarith
    · obtain ⟨prime,rem,ne⟩ := conds p hp
      have le : 71≤p := Nat.le_of_not_gt (fun lt => sm (odd_list prime rem ne lt))
      simpa [weight,sm] using (show (71:ℚ)≤(p:ℚ) by exact_mod_cast le)
  have result : (266812019116555:ℚ) ≤ ∏ p∈S,(p:ℚ) := calc
    _ = 71^10 * ∏ p∈smallOdd,weight p := by decide +kernel
    _ ≤ 71^S.card * ∏ p∈S,weight p :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤71) size) (full.trans_eq neutral)
        (Finset.prod_nonneg fun _ _ => nonneg _) (by positivity)
    _ = ∏ p∈S,(71*weight p) := by rw [Finset.prod_mul_distrib]; simp
    _ ≤ ∏ p∈S,(p:ℚ) := Finset.prod_le_prod (fun p _ => mul_nonneg (by norm_num) (nonneg p)) bound
  have castProd : ((∏ p∈S,p : ℕ):ℚ) = ∏ p∈S,(p:ℚ) := by push_cast; rfl
  rw [←castProd] at result
  exact_mod_cast result

/-- Even moduli through ten to the thirtieth power are excluded. The bound
uses the exact least possible product of ten different odd primes congruent to two modulo three. -/
theorem even_lower_bound {n : ℕ} (hn : 0<n) (ev : 2∣n) (hit : 3*cubes n=n+2) :
    1139018456720846572202801088400 ≤ n := by
  obtain ⟨size,all⟩ := even_support hn ev hit
  obtain ⟨j,r,_,val⟩ := even_solution_shape hn ev hit
  have four : 2^4∣n := by rw [val]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have expo := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp four
  let S := n.primeFactors.erase 2
  have two : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,ev,hn.ne'⟩
  have sCount : S.card+1=n.primeFactors.card := Finset.card_erase_add_one two
  have rad := least_odd_product S (by omega) (fun q h => by
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp h
    exact ⟨Nat.prime_of_mem_primeFactors mem,(all q mem).1,ne⟩)
  have sq : (∏ q∈S,q)^2 ≤ ∏ q∈S,q^(n.factorization q) := by
    rw [←Finset.prod_pow]
    apply Finset.prod_le_prod'
    intro q h
    have mem := (Finset.mem_erase.mp h).2
    have prime := Nat.prime_of_mem_primeFactors mem
    exact Nat.pow_le_pow_right prime.pos ((prime.pow_dvd_iff_le_factorization hn.ne').mp (all q mem).2)
  have pull : 2^(n.factorization 2)*(∏ q∈S,q^(n.factorization q)) = n :=
    (Finset.mul_prod_erase _ _ two).trans (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have prod := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) expo)
    ((Nat.pow_le_pow_left rad 2).trans sq)
  rw [pull] at prod
  exact prod

end CubeCounts

#print axioms CubeCounts.even_lower_bound
