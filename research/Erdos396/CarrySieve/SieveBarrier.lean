import FiniteProfile
import LockValuations
import SparseProgressions

/-! Finite sets of paid prime tests with an exactly prescribed residual
valuation profile coexist with arbitrary large-prime failures. -/
namespace LocalProgression
open CandidateScreen Finset

def sameValuations (u B t : ℕ) : Prop :=
  ∀ j∈range 18, ∀ p : ℕ, p.Prime → p≤B →
    (residual t j).factorization p=(residual u j).factorization p

theorem class_with_locked_profile (D u B : ℕ) (hd : 0<D) :
    ∃ W R : ℕ, 0<W ∧ ∀ t : ℕ, t ≡ R [MOD W] →
      t ≡ u [MOD D] ∧ passesTo B t ∧ sameValuations u B t := by
  obtain ⟨L,hl,lock⟩ := ValuationLock.lock hd u B
  obtain ⟨W,R,hw,paid⟩ := finite_tests_in_every_class L u B hl
  refine ⟨W,R,hw,?_⟩
  intro t ht
  obtain ⟨h,tests⟩ := paid t ht
  obtain ⟨cls,vals⟩ := lock t h
  exact ⟨cls,tests,vals⟩

theorem every_finite_sieve (D u i B : ℕ) (hd : 0<D) (hi : i∈range 18) :
    ∃ p : ℕ, p.Prime ∧ B<p ∧ i+1<p ∧ ∀ v H T : ℕ, 0<v →
      ∃ t : ℕ, T≤t ∧ t ≡ u [MOD D] ∧ passesTo B t ∧ sameValuations u B t ∧
        p∈(residual t i).primeFactors ∧ (residual t i).factorization p=v ∧
        carries (endpoint t) p=0 ∧ p^(H*v)≤endpoint t ∧ ¬works t := by
  obtain ⟨W,R,hw,refineClass⟩ := class_with_locked_profile D u B hd
  obtain ⟨p,hp,large,offset,all⟩ := SparseDigits.actual_progressions W R i B hw hi
  refine ⟨p,hp,large,offset,?_⟩
  intro v H T hv
  obtain ⟨t,size,cls,mem,val,zero,deep⟩ := all v H T hv
  obtain ⟨h,paid,vals⟩ := refineClass t cls
  refine ⟨t,size,h,paid,vals,mem,val,zero,deep,?_⟩
  intro works
  have impossible := works i hi p mem
  rw [val,zero] at impossible
  omega

#print axioms class_with_locked_profile
#print axioms every_finite_sieve
end LocalProgression
