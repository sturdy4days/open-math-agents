import BinaryEnd

/-! Disjoint chains and telescoping abundance when two consecutive odd support
primes satisfy p+1=2q.  The length bound comes from the earlier fixed-core argument. -/
namespace UnaryPartition
open Finset ClassSeven

def roots (S : Finset ℕ) := S.filter (fun p=>¬∃q∈S,p+1=2*q)
def chain (e j : ℕ) := (range (j+1)).image (binaryValue e)
def factor (p : ℕ) : ℚ := (p+1:ℚ)/p

def chainRatio (c : ℕ×ℕ) : ℚ := (((c.1+1)*2^c.2 : ℕ):ℚ)/(binaryValue c.1 c.2)

private theorem value_inj {e : ℕ} (he : 2<e) : Function.Injective (binaryValue e) := by
  apply StrictMono.injective
  apply strictMono_nat_of_lt_succ
  intro i
  have pos : 1<binaryValue e i := by
    have v := Nat.mul_le_mul_left (e-1) (Nat.one_le_pow i 2 (by decide))
    unfold binaryValue
    omega
  have h := binary_succ e i
  omega

theorem ratio {e : ℕ} (he : 2<e) (j : ℕ) :
    ∏p∈chain e j, factor p = chainRatio (e,j) := by
  unfold chain
  rw [prod_image (value_inj he).injOn]
  induction j with
  | zero =>
    simp [binary_start (by omega : 0<e),chainRatio,factor]
  | succ j ih =>
    rw [prod_range_succ,ih]
    have h := binary_succ e j
    have hq : (binaryValue e (j+1):ℚ)+1=2*(binaryValue e j:ℚ) := by exact_mod_cast h
    have pp (k : ℕ) : (binaryValue e k : ℚ)≠0 := by
      exact_mod_cast (show binaryValue e k≠0 by unfold binaryValue;omega)
    simp only [chainRatio,factor,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
    rw [hq,pow_succ]
    field_simp [pp]

theorem ancestor {S : Finset ℕ} (pr : ∀p∈S,p.Prime ∧ 2<p) (p : ℕ) (m : p∈S) :
    ∃e∈roots S, ∃j,p=binaryValue e j ∧ ∀i≤j,binaryValue e i∈S := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases no : ¬∃q∈S,p+1=2*q
    · have st := binary_start (show 0<p by have := (pr _ m).2;omega)
      refine ⟨p,mem_filter.mpr ⟨m,no⟩,0,st.symm,?_⟩
      intro i h
      obtain rfl := Nat.eq_zero_of_le_zero h
      simpa only [st] using m
    · obtain ⟨q,qm,link⟩ := not_not.mp no
      obtain ⟨e,em,j,qeq,earlier⟩ := ih q (by have:=(pr q qm).2;omega) qm
      have peq : p=binaryValue e (j+1) := by have := binary_succ e j;omega
      refine ⟨e,em,j+1,peq,?_⟩
      intro i h
      rcases Nat.lt_or_eq_of_le h with lt|rfl
      · exact earlier i (by omega)
      · simpa only [←peq] using m

theorem partition (S : Finset ℕ) (pr : ∀p∈S,p.Prime ∧ 2<p) :
    ∃C : List (ℕ×ℕ), C.length≤(roots S).card ∧
      (∀c∈C, 2<c.1 ∧ c.2<c.1) ∧ (∏p∈S,factor p)=(C.map chainRatio).prod := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases non : S.Nonempty
    · let p := S.max' non
      have pm : p∈S := max'_mem _ non
      obtain ⟨e,em,j,peq,allmem⟩ := ancestor pr p pm
      have es := (mem_filter.mp em).1
      have big := (pr e es).2
      have len := prime_length big (fun i hi=>(pr _ (allmem i hi)).1)
      let T := chain e j
      let R := S \ T
      have sub : T⊆S := by
        intro x xm
        obtain ⟨i,h,rfl⟩ := mem_image.mp xm
        exact allmem _ (by have hi := mem_range.mp h;omega)
      have er : e∈T := by
        exact mem_image.mpr ⟨0,mem_range.mpr (by omega),binary_start (by omega)⟩
      have rs : R⊂S := Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun eq=>by
        have ez : e∈R := eq.symm ▸ es
        exact (mem_sdiff.mp ez).2 er⟩
      obtain ⟨C,card,good,ab⟩ := ih R rs (fun z h=>pr z (mem_sdiff.mp h).1)
      have root_sub : roots R ⊆ (roots S).erase e := by
        intro z hz
        obtain ⟨zm,no⟩ := mem_filter.mp hz
        obtain ⟨zs,out⟩ := mem_sdiff.mp zm
        refine mem_erase.mpr ⟨fun eq=>out (eq ▸ er),mem_filter.mpr ⟨zs,?_⟩⟩
        rintro ⟨q,qs,link⟩
        by_cases inside : q∈T
        · obtain ⟨i,im,qeq⟩ := mem_image.mp inside
          have ilow := mem_range.mp im
          have next : z=binaryValue e (i+1) := by have := binary_succ e i;omega
          by_cases lt : i<j
          · exact out (mem_image.mpr ⟨i+1,mem_range.mpr (by omega),next.symm⟩)
          · have eq : i=j := by omega
            have too := le_max' S z zs
            have := (pr _ qs).2
            dsimp only [p] at peq
            subst i
            omega
        · exact no ⟨q,mem_sdiff.mpr ⟨qs,inside⟩,link⟩
      have num := card_le_card root_sub
      have erase := card_erase_add_one em
      refine ⟨(e,j)::C,by simp;omega,?_,?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl|mem
        · exact ⟨big,len⟩
        · exact good c mem
      · have decom := Finset.prod_sdiff sub (f:=factor)
        change (∏x∈R,factor x)*(∏x∈T,factor x)=_ at decom
        rw [←decom,ab,ratio big j]
        simp [mul_comm]
    · have eq := not_nonempty_iff_eq_empty.mp non
      subst S
      exact ⟨[],by simp,by simp,by simp⟩

#print axioms ratio
#print axioms partition
end UnaryPartition
