import SieveBarrier
import CountedProgressions

/-! Simultaneous finite-prime accuracy and explicit counts of failures at a
prescribed offset for the registered eighteen-offset test. -/
namespace LocalProgression
open CandidateScreen CarrylessFamily Finset

/-- The passing subclass is independent of the bad offset and requested counting
exponent. Once those are chosen, a single new prime works at every multiplicity
and size window. -/
theorem counted_sieve_barrier (D u B : ℕ) (hD : 0<D) :
    ∃ W R : ℕ, 0<W ∧
      (∀t:ℕ, t≡R [MOD W] → t≡u [MOD D] ∧ passesTo B t ∧ sameValuations u B t) ∧
      ∀i∈range 18, ∀m:ℕ, ∃p:ℕ, p.Prime ∧ B<p ∧ i+1<p ∧
        ∀v k:ℕ, 0<v → ∃V:Finset ℕ,
          V.card=(alphabet p (modulus*W))^k ∧ p^(m*k)≤V.card^(m+1) ∧
          ∀t∈V, t≡R [MOD W] ∧ t≡u [MOD D] ∧ passesTo B t ∧ sameValuations u B t ∧
            p^(v+k+1)≤endpoint t ∧ endpoint t<p^(v+k+2) ∧
            p∈(residual t i).primeFactors ∧ (residual t i).factorization p=v ∧
              carries (endpoint t) p=0 ∧ ¬works t := by
  obtain ⟨W,R,wpos,locked⟩ := class_with_locked_profile D u B hD
  refine ⟨W,R,wpos,locked,?_⟩
  intro i hi m
  obtain ⟨p,prime,pB,pi,all⟩ := actual_counted W R i B m wpos hi
  refine ⟨p,prime,pB,pi,?_⟩
  intro v k hv
  obtain ⟨V,card,rate,points⟩ := all v k hv
  refine ⟨V,card,rate,?_⟩
  intro t ht
  obtain ⟨cls,lb,ub,mem,valuation,zero⟩ := points t ht
  obtain ⟨old,passes,equal⟩ := locked t cls
  refine ⟨cls,old,passes,equal,lb,ub,mem,valuation,zero,?_⟩
  intro works
  have bound := works i hi p mem
  rw [valuation,zero] at bound
  omega

#print axioms counted_sieve_barrier
end LocalProgression
