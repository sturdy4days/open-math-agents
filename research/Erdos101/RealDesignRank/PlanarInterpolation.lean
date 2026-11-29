import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R1_H4_R1_H2_R1

/-!
# Supported interpolation on collinear triples

The matrix estimate is the real three-entry case of Dvir, Saraf and
Wigderson, *Improved rank bounds for design matrices and a new proof of
Kelly’s theorem*, Corollary 1.4 (arXiv:1211.0330). We prove the estimate
by row replication, approximate scaling, and a trace bound for the
normalized Gram matrix. Restricting to the points that occur in a row
then gives the bound on the full space of supported interpolating labels.

The ambient geometric problem uses the center-potential formulation of
survexman in open-math-agents pull request 72894.
-/

section
namespace RealDesign
open Finset

theorem cover_fiber {I:Type*} [Fintype I] [DecidableEq I] (k:ℕ) (i:I) :
    (univ.filter (fun r:I×Fin k=>r.1=i)).card=k := by
  classical
  let g (z:Fin k):I×Fin k := (i,z)
  have inj : Function.Injective g := fun _ _ h=>congrArg Prod.snd h
  have eq : (univ.filter (fun r:I×Fin k=>r.1=i))=(univ:Finset (Fin k)).image g := by
    ext ⟨j,a⟩
    simp only [mem_filter,mem_univ,true_and,mem_image,g,Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨a,h.symm,rfl⟩
    · rintro ⟨_,h,_⟩
      exact h.symm
  rw [eq,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem design_cover {E I:Type*} [Fintype E] [Fintype I] [DecidableEq E]
    (A:Matrix E I ℝ) (k:ℕ) (row : ∀e,(univ.filter (fun i=>A e i≠0)).card≤3)
    (degree:∀i,k≤(univ.filter (fun e=>A e i≠0)).card)
    (linear:∀i j,i≠j → (univ.filter (fun e=>A e i≠0 ∧ A e j≠0)).card≤1) :
    ∃rep:I×Fin k→E,(∀r,A (rep r) r.1≠0) ∧
      (∀e,(univ.filter (fun r=>rep r=e)).card≤3) ∧
      (∀i j,i≠j → (univ.filter (fun r=>A (rep r) i≠0 ∧ A (rep r) j≠0)).card≤3) := by
  classical
  choose S incident card using fun i=>Finset.exists_subset_card_eq (degree i)
  let bij (i:I) : Fin k ≃ S i := (Fintype.equivFinOfCardEq (show Fintype.card (S i)=k by simpa using card i)).symm
  let rep (r:I×Fin k) : E := (bij r.1 r.2).val
  have anchor (r:I×Fin k) : A (rep r) r.1≠0 := (mem_filter.mp (incident r.1 (bij r.1 r.2).property)).2
  have fibers (e:E) : (univ.filter (fun r=>rep r=e)).card≤3 := by
    apply le_trans (card_le_card_of_injOn (s:=univ.filter (fun r=>rep r=e))
      (t:=univ.filter (fun i=>A e i≠0)) Prod.fst ?_ ?_) (row e)
    · intro r m
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2 ▸ anchor r⟩
    · rintro ⟨i,a⟩ ma ⟨j,b⟩ mb same
      change i=j at same
      subst j
      have eq:=((mem_filter.mp ma).2).trans ((mem_filter.mp mb).2).symm
      have ab : a=b := (bij i).injective (Subtype.ext eq)
      exact congrArg (fun c:Fin k=>(i,c)) ab
  refine ⟨rep,anchor,fibers,?_⟩
  intro i j ne
  let copies:=univ.filter (fun r=>A (rep r) i≠0 ∧ A (rep r) j≠0)
  by_cases has:copies.Nonempty
  · obtain ⟨r0,h0⟩:=has
    have src {r:I×Fin k} (m:r∈copies) : rep r∈univ.filter (fun e=>A e i≠0 ∧ A e j≠0) :=
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩
    have sub : copies⊆univ.filter (fun r=>rep r=rep r0) :=
      fun r m=>mem_filter.mpr ⟨mem_univ _,card_le_one.mp (linear i j ne) _ (src m) _ (src h0)⟩
    exact (card_le_card sub).trans (fibers _)
  · change copies.card≤3
    simp [Finset.not_nonempty_iff_eq_empty.mp has]

end RealDesign
end

section
namespace RealDesign
open Finset
open scoped BigOperators
variable {E I : Type*} [Fintype E] [Fintype I] [DecidableEq I]

private theorem weak_mass (b:E→I→ℝ) (nonneg:∀r j,0≤b r j) (a:E→I)
    (anchor:∀r,0<b r (a r)) {k:ℕ} (hk:0<k)
    (fiber:∀i,(univ.filter fun r=>a r=i).card=k) :
    ∃c:I→ℝ, (∀i,0<c i) ∧ ∀i, 3*(k:ℝ)/4 ≤ ∑r, b r i*c i/(∑j,b r j*c j) := by
  classical
  let Z (c:I→ℝ) (r:E) := ∑j,b r j*c j
  let P (c:I→ℝ) := ∑r, (Real.log (Z c r) - Real.log (c (a r)))
  let values : Set ℝ := {t | ∃c:I→ℝ, (∀i,0<c i) ∧ P c=t}
  have leZ {c:I→ℝ} (pos:∀i,0<c i) (r:E) (j:I) : b r j*c j≤Z c r :=
    single_le_sum (f:=fun i=>b r i*c i) (fun i _=>mul_nonneg (nonneg r i) (pos i).le) (mem_univ j)
  have zpos {c:I→ℝ} (pos:∀i,0<c i) (r:E) : 0<Z c r :=
    (mul_pos (anchor r) (pos (a r))).trans_le (leZ pos r (a r))
  have lower : BddBelow values := by
    refine ⟨∑r,Real.log (b r (a r)),?_⟩
    rintro t ⟨c,pos,rfl⟩
    apply sum_le_sum
    intro r _
    have h := Real.log_le_log (mul_pos (anchor r) (pos (a r))) (leZ pos r (a r))
    rw [Real.log_mul (anchor r).ne' (pos _).ne'] at h
    linarith
  have nonempty : values.Nonempty := ⟨P (fun _=>1),fun _=>1,fun _=>zero_lt_one,rfl⟩
  have kp : (0:ℝ)<k := by exact_mod_cast hk
  obtain ⟨t,⟨c,pos,rfl⟩,near⟩ := exists_lt_of_csInf_lt nonempty
    (show sInf values < sInf values + (k:ℝ)/100 by linarith)
  refine ⟨c,pos,?_⟩
  intro i
  let u : I→ℝ := fun j=>c j * (if j=i then 5/4 else 1)
  have pu (j:I) : 0<u j := by apply mul_pos (pos j); split <;> norm_num
  have delta : P c-(k:ℝ)/100 ≤ P u := by
    have hb := csInf_le lower (show P u∈values from ⟨u,pu,rfl⟩)
    linarith
  let w (r:E) := b r i * c i / Z c r
  have changeZ (r:E) : Z u r=Z c r*(1+w r/4) := by
    have he : ∀j:I,b r j*u j = b r j*c j+(if j=i then b r i*c i/4 else 0) := by
      intro j
      by_cases eq:j=i
      · subst j; simp [u]; ring
      · simp [u,eq]
    change (∑j,b r j*u j)=_
    simp_rw [he]
    rw [sum_add_distrib]
    simp only [sum_ite_eq',mem_univ,if_true]
    change Z c r + b r i*c i/4 = _
    dsimp [w]
    field_simp [(zpos pos r).ne']
  have step (r:E) : Real.log (Z u r) - Real.log (u (a r)) ≤
      (Real.log (Z c r) - Real.log (c (a r))) +
      (w r/4 - (if a r=i then Real.log (5/4) else 0)) := by
    have wn : 0≤w r := div_nonneg (mul_nonneg (nonneg r i) (pos i).le) (zpos pos r).le
    have plus : 0<1+w r/4 := by linarith
    have logle := Real.log_le_sub_one_of_pos plus
    rw [changeZ,Real.log_mul (zpos pos r).ne' plus.ne']
    by_cases eq:a r=i
    · simp only [u,eq,if_true,Real.log_mul (pos i).ne' (by norm_num : (5/4:ℝ)≠0)]
      linarith
    · simp only [u,eq,if_false,mul_one,sub_zero]
      linarith
  have total := sum_le_sum (s:=univ) (fun r _=>step r)
  have count : (∑r, if a r=i then Real.log (5/4) else 0) = (k:ℝ)*Real.log (5/4) := by
    rw [←sum_filter, sum_const, fiber, nsmul_eq_mul]
  rw [sum_add_distrib,sum_sub_distrib (f:=fun r=>w r/4),count, ←sum_div] at total
  change P u ≤ P c + _ at total
  have ll := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<5/4)
  norm_num at ll
  have gain := mul_le_mul_of_nonneg_left ll kp.le
  change 3*(k:ℝ)/4 ≤ ∑r,w r
  linarith

theorem weak_scaling (D : Matrix E I ℝ) (a:E→I)
    (anchor:∀r,D r (a r)≠0) {k:ℕ} (hk:0<k)
    (fiber:∀i,(univ.filter fun r=>a r=i).card=k) :
    ∃ row:E→ℝ, ∃col:I→ℝ, (∀r,0<row r) ∧ (∀i,0<col i) ∧
      (∀r,∑i,(row r*D r i*col i)^2=1) ∧ ∀i,3*(k:ℝ)/4≤∑r,(row r*D r i*col i)^2 := by
  classical
  obtain ⟨c,pos,mass⟩ := weak_mass (fun r j=>(D r j)^2) (fun r j=>sq_nonneg _) a
    (fun r=>sq_pos_of_ne_zero (anchor r)) hk fiber
  let Z (r:E) := ∑j,(D r j)^2*c j
  have zp (r:E) : 0<Z r := lt_of_lt_of_le (mul_pos (sq_pos_of_ne_zero (anchor r)) (pos _))
    (single_le_sum (f:=fun j=>(D r j)^2*c j) (fun j _=>mul_nonneg (sq_nonneg _) (pos j).le) (mem_univ (a r)))
  let row (r:E) := (Real.sqrt (Z r))⁻¹
  let col (i:I) := Real.sqrt (c i)
  have eq (r:E) (i:I) : (row r*D r i*col i)^2 = (D r i)^2*c i/Z r := by
    simp only [row,col,mul_pow,inv_pow,Real.sq_sqrt (zp _).le,Real.sq_sqrt (pos _).le,div_eq_mul_inv]
    ring
  refine ⟨row,col,fun r=>inv_pos.mpr (Real.sqrt_pos.mpr (zp r)),fun i=>Real.sqrt_pos.mpr (pos i),?_,?_⟩
  · intro r
    simp_rw [eq]
    rw [←sum_div]
    exact div_self (zp r).ne'
  · intro i
    simpa only [eq] using mass i

end RealDesign
end

section
open Finset
open scoped BigOperators
namespace RealDesign

variable {E I : Type*} [Fintype E] [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem column_pair_energy (B : Matrix E I ℝ) (i j : I)
    (few : (univ.filter (fun r => B r i ≠ 0 ∧ B r j ≠ 0)).card ≤ 3) :
    (∑ r, B r i * B r j)^2 ≤ 3 * ∑ r, (B r i)^2 * (B r j)^2 := by
  classical
  let S := univ.filter (fun r => B r i ≠ 0 ∧ B r j ≠ 0)
  let f := fun r => B r i * B r j
  have vanishes (r : E) (outside : r ∉ S) : f r = 0 := by
    by_cases h : B r i = 0
    · simp [f, h]
    · have h' : B r j = 0 := by
        by_contra hn
        exact outside (by simp [S,h,hn])
      simp [f,h']
  have restrict : ∑ r ∈ S, f r = ∑ r, f r :=
    sum_subset (subset_univ _) fun r _ hi => vanishes r hi
  have squares : ∑ r ∈ S, (f r)^2 = ∑ r, (B r i)^2 * (B r j)^2 := by
    rw [sum_subset (subset_univ S) (fun r _ hi => by simp [vanishes r hi])]
    simp only [f,mul_pow]
  have count : (S.card : ℝ) ≤ 3 := by exact_mod_cast few
  change (∑ r, f r)^2 ≤ _
  rw [← restrict, ← squares]
  exact (sq_sum_le_card_mul_sum_sq (s:=S) (f:=f)).trans
    (mul_le_mul_of_nonneg_right count (sum_nonneg fun r _ => sq_nonneg _))

theorem sparse_gram_energy (B : Matrix E I ℝ)
    (norm : ∀r, ∑ i, (B r i)^2 = 1)
    (overlap : ∀i j : I, i ≠ j →
      (univ.filter (fun r => B r i ≠ 0 ∧ B r j ≠ 0)).card ≤ 3) :
    (∑ i, ∑ j ∈ univ.erase i, (∑ r, B r i * B r j)^2) ≤ 3 * (Fintype.card E : ℝ) := by
  classical
  have row (r : E) : ∑ i, ∑ j, (B r i)^2 * (B r j)^2 = 1 := by
    simp_rw [← mul_sum, norm, mul_one]
    exact norm r
  calc
    _ ≤ ∑ i, ∑ j ∈ univ.erase i, 3 * ∑ r, (B r i)^2 * (B r j)^2 := by
      exact sum_le_sum fun i _ => sum_le_sum fun j hj =>
        column_pair_energy B i j (overlap i j (ne_of_mem_erase hj).symm)
    _ ≤ ∑ i, ∑ j, 3 * ∑ r, (B r i)^2 * (B r j)^2 := by
      exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (erase_subset i univ)
        (fun j _ _ => by positivity)
    _ = 3 * ∑ r, ∑ i, ∑ j, (B r i)^2 * (B r j)^2 := by
      conv_lhs => simp only [← mul_sum]
      apply congrArg (fun a : ℝ => 3 * a)
      calc
        _ = ∑ i, ∑ r, ∑ j, (B r i)^2 * (B r j)^2 := sum_congr rfl fun i _ => sum_comm
        _ = _ := sum_comm
    _ = _ := by simp [row]

end RealDesign
end

section
namespace DesignNormalize
open Matrix Finset
open scoped Matrix Classical

theorem exists_normalized_gram {E I : Type*} [Fintype E] [Fintype I]
    (B : Matrix E I ℝ) (k : ℕ) (positive : 0 < k) (size : Fintype.card E = k*Fintype.card I)
    (norms : ∀ i, 3*(k:ℝ)/4 ≤ ∑ r, (B r i)^2)
    (energy : (∑ i, ∑ j ∈ univ.erase i, (∑ r, B r i*B r j)^2) ≤ 3*(Fintype.card E:ℝ)) :
    ∃ N : Matrix E I ℝ, N.rank = B.rank ∧ (∀ i, (Nᵀ * N) i i = 1) ∧
      (k:ℝ)*(∑ i, ∑ j, if i=j then 0 else ((Nᵀ * N) i j)^2) ≤ 6*(Fintype.card I:ℝ) := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast positive
  let d (i : I) := ∑ r, (B r i)^2
  let q (i : I) := Real.sqrt (d i)
  have dp (i : I) : 0 < d i := (by positivity : 0 < 3*(k:ℝ)/4).trans_le (norms i)
  have qp (i : I) : 0 < q i := Real.sqrt_pos.mpr (dp i)
  have qs (i : I) : q i ^ 2 = d i := Real.sq_sqrt (dp i).le
  let N := B * diagonal (fun i => (q i)⁻¹)
  have rank : N.rank = B.rank := by
    apply rank_mul_eq_left_of_det_ne_zero
    rw [det_diagonal]
    exact prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (qp i).ne'
  let G := Nᵀ*N
  have product (i j : I) :
      G i j * (q i*q j) = ∑ r, B r i*B r j := by
    dsimp only [G]
    rw [mul_apply,Finset.sum_mul]
    simp only [transpose_apply,N,mul_diagonal]
    apply sum_congr rfl
    intro r _
    field_simp [(qp i).ne',(qp j).ne']
  have one (i : I) : G i i = 1 := by
    have h := product i i
    have eq : (∑ r, B r i * B r i) = d i := by simp [d,pow_two]
    rw [←sq,qs,eq] at h
    exact (mul_right_cancel₀ (dp i).ne' (h.trans (one_mul _).symm))
  have bound (i j : I) :
      (9*(k:ℝ)^2)*(G i j)^2 ≤ 16*(∑ r, B r i*B r j)^2 := by
    have dd := mul_le_mul (norms i) (norms j)
      (by positivity : 0 ≤ 3*(k:ℝ)/4) (dp i).le
    have d2 : 9*(k:ℝ)^2 ≤ 16*(d i*d j) := by dsimp only [d]; linarith only [dd]
    rw [←product, mul_pow, mul_pow, qs, qs]
    calc
      _ ≤ (16*(d i*d j))*(G i j)^2 := mul_le_mul_of_nonneg_right d2 (sq_nonneg _)
      _ = _ := by ring
  let total := ∑ i, ∑ j ∈ univ.erase i, (G i j)^2
  have sumBound : 9*(k:ℝ)^2*total ≤ 16* (3*(Fintype.card E:ℝ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left energy (by norm_num : (0:ℝ)≤16))
    dsimp only [total]
    simp only [Finset.mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => bound i j
  have totalEq : (∑ i, ∑ j, if i=j then 0 else (G i j)^2) = total := by
    apply sum_congr rfl
    intro i _
    rw [← sum_erase_add _ _ (mem_univ i)]
    simp only [if_true,add_zero]
    apply sum_congr rfl
    intro j hm
    exact if_neg (ne_of_mem_erase hm).symm
  have se : (Fintype.card E:ℝ) = (k:ℝ)*(Fintype.card I:ℝ) := by exact_mod_cast size
  refine ⟨N,rank,one,?_⟩
  change (k:ℝ)*(∑ i, ∑ j, if i=j then 0 else (G i j)^2) ≤ _
  rw [totalEq]
  rw [se] at sumBound
  apply le_of_mul_le_mul_left (a := 9*(k:ℝ)) _ (by positivity)
  have countNonnegative : (0:ℝ) ≤ Fintype.card I := by positivity
  nlinarith only [sumBound,mul_nonneg hk.le countNonnegative]

end DesignNormalize
end

section
namespace DesignSpectral
open Matrix Finset
open scoped Matrix
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

theorem trace_square_gap {G:Matrix I I ℝ} (herm:G.IsHermitian) :
    Matrix.trace ((1-G)^2) = ∑ i,(1-herm.eigenvalues i)^2 := by
  classical
  let e:=herm.eigenvalues
  let D : Matrix I I ℝ := Matrix.diagonal e
  let U:=herm.eigenvectorUnitary
  let φ:=Unitary.conjStarAlgAut ℝ (Matrix I I ℝ) U
  have spec : G=φ D := by simpa [φ,U,D,e] using herm.spectral_theorem
  have diag : (1-D)^2=Matrix.diagonal (fun i=>(1-e i)^2) := by
    change (1-Matrix.diagonal e)^2=_
    rw [←Matrix.diagonal_one,Matrix.diagonal_sub,pow_two,Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp [pow_two]
  calc Matrix.trace ((1-G)^2) = Matrix.trace (φ ((1-D)^2)) := by rw [map_pow,map_sub,map_one,←spec]
       _ = Matrix.trace ((1-D)^2) := by
         dsimp only [φ]
         rw [Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,one_mul]
       _ = _ := by rw [diag,Matrix.trace_diagonal]

theorem nullity_le_trace_square {G:Matrix I I ℝ} (herm:G.IsHermitian) :
    (Module.finrank ℝ (LinearMap.ker G.mulVecLin):ℝ) ≤ Matrix.trace ((1-G)^2) := by
  classical
  let e:=herm.eigenvalues
  have count : (univ.filter (fun i=>e i=0)).card = Module.finrank ℝ (LinearMap.ker G.mulVecLin) := by
    have total := LinearMap.finrank_range_add_finrank_ker G.mulVecLin
    change G.rank + _ = _ at total
    rw [herm.rank_eq_card_non_zero_eigs,Fintype.card_subtype,Module.finrank_fintype_fun_eq_card] at total
    have split := card_filter_add_card_filter_not (s:=univ) (fun i=>e i=0)
    simp only [card_univ] at split
    change ((univ.filter (fun i=>e i≠0)).card + _) = _ at total
    exact Nat.add_left_cancel ((Nat.add_comm ..).trans (split.trans total.symm))
  rw [←count,trace_square_gap herm]
  calc (((univ.filter (fun i=>e i=0)).card:ℕ):ℝ) = ∑i,if e i=0 then (1:ℝ) else 0 := by simp
       _ ≤ ∑i,(1-e i)^2 := sum_le_sum (fun i _=>by split_ifs with hi; simp [hi]; exact sq_nonneg _)

theorem normalized_gram_nullity (M:Matrix J I ℝ)
    (norms:∀i,(Mᵀ*M) i i=1) :
    (Module.finrank ℝ (LinearMap.ker M.mulVecLin):ℝ) ≤ ∑i,∑j,if i=j then 0 else ((Mᵀ*M) i j)^2 := by
  classical
  let G:=Mᵀ*M
  have sym : Gᵀ=G := by simp [G,Matrix.transpose_mul]
  have herm : G.IsHermitian := by simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using sym
  have h := nullity_le_trace_square herm
  rw [Matrix.ker_mulVecLin_transpose_mul_self] at h
  refine h.trans_eq ?_
  rw [pow_two,Matrix.trace]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases ij:i=j
  · subst j; simp [Matrix.sub_apply,G,norms]
  · have s : G j i=G i j := congrFun (congrFun sym i) j
    change (1-G) i j * (1-G) j i = if i=j then 0 else (G i j)^2
    simp [Matrix.sub_apply,ij,Ne.symm ij,s,pow_two]

end DesignSpectral
end

section
open Finset Matrix
open scoped BigOperators Classical
namespace RealDesign

theorem additive_design_bound (E I : Type) [Fintype E] [Fintype I]
    (A : Matrix E I ℝ) (k : ℕ) (hk : 0 < k)
    (row : ∀e,(univ.filter fun i => A e i ≠ 0).card ≤ 3)
    (degree : ∀i,k ≤ (univ.filter fun e => A e i ≠ 0).card)
    (linear : ∀i j : I, i ≠ j → (univ.filter fun e => A e i ≠ 0 ∧ A e j ≠ 0).card ≤ 1) :
    k * Fintype.card I ≤ k * A.rank + 6 * Fintype.card I := by
  obtain ⟨rep,anchor,_,overlap⟩ := design_cover A k row degree linear
  let D := A.submatrix rep id
  obtain ⟨r,c,rpos,cpos,rows,cols⟩ := weak_scaling D Prod.fst anchor hk (cover_fiber k)
  let B : Matrix (I × Fin k) I ℝ := fun e i => r e * D e i * c i
  have bne (e : I × Fin k) (i : I) : B e i ≠ 0 ↔ A (rep e) i ≠ 0 := by
    simp [B,D,(rpos e).ne',(cpos i).ne']
  have energy := sparse_gram_energy B rows (by
    intro i j hij
    simpa only [bne] using overlap i j hij)
  have nr : Fintype.card (I × Fin k) = k * Fintype.card I := by simp [Nat.mul_comm]
  obtain ⟨N,rankN,unit,budget⟩ := DesignNormalize.exists_normalized_gram B k hk nr cols energy
  have identity : B = diagonal r * D * diagonal c := by
    ext e i
    simp [B,diagonal_mul,mul_diagonal]
  have leA : N.rank ≤ A.rank := by
    rw [rankN,identity]
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (A.rank_submatrix_le rep id))
  have nullity := DesignSpectral.normalized_gram_nullity N unit
  have small : k * Module.finrank ℝ (LinearMap.ker N.mulVecLin) ≤ 6 * Fintype.card I := by
    exact_mod_cast ((mul_le_mul_of_nonneg_left nullity (by positivity : 0 ≤ (k:ℝ))).trans budget)
  have split : N.rank + Module.finrank ℝ (LinearMap.ker N.mulVecLin) = Fintype.card I := by
    rw [Matrix.rank,LinearMap.finrank_range_add_finrank_ker,Module.finrank_fintype_fun_eq_card]
  calc
    k * Fintype.card I = k * N.rank + k * Module.finrank ℝ (LinearMap.ker N.mulVecLin) := by
      rw [←Nat.mul_add,split]
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left k leA) small

end RealDesign
end

section
namespace TripleClosure
variable {I E : Type*}

def interpolationSpace (T : Finset E) (x y z : E→I) (t : E→ℝ) : Submodule ℝ (I→ℝ) where
  carrier := {u | ∀ e ∈ T, u (z e) = (1 - t e) * u (x e) + t e * u (y e)}
  zero_mem' := by intro e he; simp
  add_mem' := by
    intro u v hu hv e he
    change u (z e)+v (z e)=(1-t e)*(u (x e)+v (x e))+t e*(u (y e)+v (y e))
    rw [hu e he,hv e he]; ring
  smul_mem' := by
    intro a u hu e he
    change a*u (z e)=(1-t e)*(a*u (x e))+t e*(a*u (y e))
    rw [hu e he]; ring

end TripleClosure
end

section
namespace TripleClosure
open Finset
variable {I E : Type*} [DecidableEq I]

def vertices (x y z : E→I) (e:E) : Finset I := {x e,y e,z e}

noncomputable def matrix (x y z:E→I) (t:E→ℝ) : Matrix E I ℝ := fun e i =>
  (if i=z e then 1 else 0) -
  (if i=x e then 1-t e else 0) -
  (if i=y e then t e else 0)

theorem entry_nonzero_iff {x y z:E→I} {t:E→ℝ} {e:E} {i:I}
    (dxy:x e≠y e) (dxz:x e≠z e) (dyz:y e≠z e) (t0:t e≠0) (t1:t e≠1) :
    matrix x y z t e i ≠ 0 ↔ i∈vertices x y z e := by
  by_cases hx : i=x e
  · subst i
    simp [vertices,matrix,dxy,dxz,sub_ne_zero.mpr t1]
  by_cases hy : i=y e
  · subst i
    simp [vertices,matrix,hx,dyz,t0]
  by_cases hz : i=z e
  · subst i
    simp [vertices,matrix,hx,hy]
  simp [vertices,matrix,hx,hy,hz]

theorem triple_design [Fintype I] [Fintype E]
    (x y z:E→I) (t:E→ℝ) (k:ℕ)
    (sep : ∀e,x e≠y e ∧ x e≠z e ∧ y e≠z e) (nondeg : ∀e,t e≠0 ∧ t e≠1)
    (degree : ∀i, k ≤ (univ.filter (fun e=>i∈vertices x y z e)).card)
    (linear : ∀e f i j, i≠j → i∈vertices x y z e → j∈vertices x y z e →
      i∈vertices x y z f → j∈vertices x y z f → e=f) :
    (∀e, (univ.filter (fun i=>matrix x y z t e i≠0)).card=3) ∧
    (∀i,k ≤ (univ.filter (fun e=>matrix x y z t e i≠0)).card) ∧
    (∀i j:I,i≠j →
      (univ.filter (fun e=>matrix x y z t e i≠0 ∧ matrix x y z t e j≠0)).card≤1) := by
  classical
  have nz (e:E) (i:I) := entry_nonzero_iff (i:=i) (sep e).1 (sep e).2.1 (sep e).2.2
    (nondeg e).1 (nondeg e).2
  refine ⟨?_,?_,?_⟩
  · intro e
    have eqn : univ.filter (fun i=>matrix x y z t e i≠0) = vertices x y z e := by
      ext i
      simp [nz]
    rw [eqn]
    simp [vertices,(sep e).1,(sep e).2.1,(sep e).2.2]
  · intro i
    simpa only [nz] using degree i
  · intro i j ne
    apply card_le_one.mpr
    intro e em f fm
    obtain ⟨ei,ej⟩ := (mem_filter.mp em).2
    obtain ⟨fi,fj⟩ := (mem_filter.mp fm).2
    exact linear e f i j ne ((nz e i).mp ei) ((nz e j).mp ej) ((nz f i).mp fi) ((nz f j).mp fj)

theorem row_apply [Fintype I] (x y z:E→I) (t:E→ℝ) (u:I→ℝ) (e:E) :
    ((matrix x y z t).mulVec u) e = u (z e) - (1-t e)*u (x e) - t e*u (y e) := by
  classical
  simp only [Matrix.mulVec,dotProduct,matrix,sub_mul,ite_mul,zero_mul,one_mul,
    sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem interpolation_ker [Fintype I] [Fintype E] (x y z:E→I) (t:E→ℝ) :
    LinearMap.ker (matrix x y z t).mulVecLin = interpolationSpace (univ:Finset E) x y z t := by
  ext u
  change (matrix x y z t).mulVec u=0 ↔ ∀e∈(univ:Finset E),u (z e)=(1-t e)*u (x e)+t e*u (y e)
  constructor
  · intro h e _
    have eqn := congrFun h e
    rw [row_apply] at eqn
    change _= (0:ℝ) at eqn
    linarith
  · intro h
    funext e
    rw [row_apply,h e (mem_univ e)]
    change _=(0:ℝ)
    ring

theorem rank_nullity [Fintype I] [Fintype E] (x y z:E→I) (t:E→ℝ) :
    (matrix x y z t).rank + Module.finrank ℝ (interpolationSpace (univ:Finset E) x y z t) =
      Fintype.card I := by
  rw [←interpolation_ker, Matrix.rank, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_fintype_fun_eq_card]

/-- Once the published rank bound is supplied for this matrix, nullity times
the minimum column degree is at most six times the number of columns. -/
theorem nullity_from_rank [Fintype I] [Fintype E] (x y z:E→I) (t:E→ℝ) (k:ℕ)
    (bound : k*Fintype.card I ≤ k*(matrix x y z t).rank + 6*Fintype.card I) :
    k*Module.finrank ℝ (interpolationSpace (univ:Finset E) x y z t) ≤ 6*Fintype.card I := by
  have split := congrArg (k*·) (rank_nullity x y z t)
  simp only [Nat.mul_add] at split
  omega

end TripleClosure
end

section
namespace TripleClosure
open Finset
variable {I E:Type*} [Fintype E] [DecidableEq I]

theorem supported_finrank (S : Finset I) (x y z:E→↥S) (t:E→ℝ)
    (K : Submodule ℝ (I→ℝ))
    (off : ∀u∈K,∀i∉S,u i=0)
    (on : ∀u∈K,∀e:E,u (z e)=(1-t e)*u (x e)+t e*u (y e)) :
    Module.finrank ℝ K ≤ Module.finrank ℝ (interpolationSpace (univ:Finset E) x y z t) := by
  let restrict : K →ₗ[ℝ] interpolationSpace (univ:Finset E) x y z t :=
    { toFun := fun u => ⟨fun i=>u.val i.val, fun e _=>on u.val u.property e⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply LinearMap.finrank_le_finrank_of_injective (f:=restrict)
  intro u v same
  apply Subtype.ext
  funext i
  by_cases h : i∈S
  · exact congrArg (fun f : interpolationSpace (univ:Finset E) x y z t => f.val ⟨i,h⟩) same
  · rw [off u.val u.property i h,off v.val v.property i h]

/-- A uniform rank estimate for real three-entry design matrices yields the
active-support nullity estimate in the proposed geometric reduction. -/
theorem supported_from_design (S:Finset I) (x y z:E→↥S) (t:E→ℝ) (k:ℕ)
    (sep : ∀e,x e≠y e ∧ x e≠z e ∧ y e≠z e) (nondeg : ∀e,t e≠0 ∧ t e≠1)
    (degree : ∀i, k ≤ (univ.filter (fun e=>i∈vertices x y z e)).card)
    (linear : ∀e f i j, i≠j → i∈vertices x y z e → j∈vertices x y z e →
      i∈vertices x y z f → j∈vertices x y z f → e=f)
    (designRank : ∀M:Matrix E (↥S) ℝ,
      (∀e,(univ.filter (fun i=>M e i≠0)).card=3) →
      (∀i,k ≤ (univ.filter (fun e=>M e i≠0)).card) →
      (∀i j:↥S,i≠j → (univ.filter (fun e=>M e i≠0 ∧ M e j≠0)).card≤1) →
      k*S.card ≤ k*M.rank+6*S.card)
    (K:Submodule ℝ (I→ℝ)) (off : ∀u∈K,∀i∉S,u i=0)
    (on : ∀u∈K,∀e:E,u (z e)=(1-t e)*u (x e)+t e*u (y e)) :
    k*Module.finrank ℝ K ≤ 6*S.card := by
  obtain ⟨rows,cols,overlap⟩ := triple_design x y z t k sep nondeg degree linear
  have fromPaper := designRank _ rows cols overlap
  have rank := nullity_from_rank x y z t k (by simpa using fromPaper)
  exact (Nat.mul_le_mul_left k (supported_finrank S x y z t K off on)).trans (by simpa using rank)

end TripleClosure
end

section
namespace TripleClosure
open Finset EuclideanGeometry
open scoped Classical
abbrev PlaneTriple (W:Finset ℝ²) := W × W × W

theorem point_pair_unique {W:Finset ℝ²} {T:Finset (PlaneTriple W)}
    (linj:(T:Set (PlaneTriple W)).InjOn (fun e=>line[ℝ,(e.1:ℝ²),(e.2.1:ℝ²)]))
    (third:∀e∈T,(e.2.2:ℝ²)∈line[ℝ,(e.1:ℝ²),(e.2.1:ℝ²)]) :
    ∀e∈T, ∀f∈T, ∀i j:W, i≠j →
       i∈({e.1,e.2.1,e.2.2}:Finset W) → j∈({e.1,e.2.1,e.2.2}:Finset W) →
       i∈({f.1,f.2.1,f.2.2}:Finset W) → j∈({f.1,f.2.1,f.2.2}:Finset W) → e=f := by
  have on (e:PlaneTriple W) (em:e∈T) (i:W) (im:i∈({e.1,e.2.1,e.2.2}:Finset W)) :
      (i:ℝ²)∈line[ℝ,(e.1:ℝ²),(e.2.1:ℝ²)] := by
    simp only [mem_insert,mem_singleton] at im
    rcases im with rfl|rfl|rfl
    · exact left_mem_affineSpan_pair ..
    · exact right_mem_affineSpan_pair ..
    · exact third e em
  intro e em f fm i j ne ei ej fi fj
  have n := Subtype.coe_ne_coe.mpr ne
  have lineE := affineSpan_pair_eq_of_mem_of_mem_of_ne (on e em i ei) (on e em j ej) n
  have lineF := affineSpan_pair_eq_of_mem_of_mem_of_ne (on f fm i fi) (on f fm j fj) n
  exact linj em fm (lineE.symm.trans lineF)

end TripleClosure
end

section
namespace TripleClosure
open EuclideanGeometry Finset
open scoped Classical

theorem planar_H1_of_additive_design_rank
    (dsw : ∀ (E V : Type) [Fintype E] [Fintype V] (M : Matrix E V ℝ) (k : ℕ),
      0 < k →
      (∀ e, (univ.filter fun i => M e i ≠ 0).card ≤ 3) →
      (∀ i, k ≤ (univ.filter fun e => M e i ≠ 0).card) →
      (∀ i j : V, i ≠ j → (univ.filter fun e => M e i ≠ 0 ∧ M e j ≠ 0).card ≤ 1) →
      k * Fintype.card V ≤ k * M.rank + 6 * Fintype.card V) :
    OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro W T t k
  dsimp only
  intro degree geom inj K memK
  let v (e : W × W × W) : Finset W := {e.1,e.2.1,e.2.2}
  let S := T.biUnion v
  have active (e : T) : e.val.1 ∈ S ∧ e.val.2.1 ∈ S ∧ e.val.2.2 ∈ S := by
    have sub : v e.val ⊆ S := subset_biUnion_of_mem v e.property
    exact ⟨sub (by simp [v]),sub (by simp [v]),sub (by simp [v])⟩
  let x (e : T) : S := ⟨e.val.1,(active e).1⟩
  let y (e : T) : S := ⟨e.val.2.1,(active e).2.1⟩
  let z (e : T) : S := ⟨e.val.2.2,(active e).2.2⟩
  have sep (e : T) : e.val.1 ≠ e.val.2.1 ∧ e.val.1 ≠ e.val.2.2 ∧ e.val.2.1 ≠ e.val.2.2 := by
    have card : ({e.val.1,e.val.2.1,e.val.2.2} : Finset W).card = 3 := (geom e).1
    have small (a b : W) : ({a,b} : Finset W).card ≤ 2 := card_le_two
    refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
    · rw [h,insert_idem] at card
      exact (by omega : ¬ (3 ≤ 2)) (card ▸ small _ _)
    · rw [h,insert_comm,insert_eq_of_mem (mem_singleton_self _)] at card
      exact (by omega : ¬ (3 ≤ 2)) (card ▸ small _ _)
    · rw [h,insert_eq_of_mem (mem_singleton_self _)] at card
      exact (by omega : ¬ (3 ≤ 2)) (card ▸ small _ _)
  have ident (i : S) (e : T) : i ∈ vertices x y z e ↔ i.val ∈ v e.val := by
    simp only [vertices,v,mem_insert,mem_singleton]
    exact or_congr Subtype.ext_iff (or_congr Subtype.ext_iff Subtype.ext_iff)
  refine supported_from_design S x y z t k (fun e =>
    ⟨fun h => (sep e).1 (congrArg Subtype.val h),
     fun h => (sep e).2.1 (congrArg Subtype.val h),
     fun h => (sep e).2.2 (congrArg Subtype.val h)⟩) ?_ ?_ ?_ ?_ K
      (fun f hf => ((memK f).mp hf).1) (fun f hf => ((memK f).mp hf).2)
  · intro e
    constructor
    · intro eqn
      exact (sep e).2.1 (Subtype.ext (by simpa [eqn] using (geom e).2.symm))
    · intro eqn
      exact (sep e).2.2 (Subtype.ext (by simpa [eqn] using (geom e).2.symm))
  · intro i
    have count : (univ.filter (fun e : T => i ∈ vertices x y z e)).card =
        (T.filter (fun e => i.val ∈ v e)).card := by
      simp only [ident]
      change (T.attach.filter (fun e : T => i.val ∈ v e.val)).card = _
      rw [filter_attach (fun e => i.val ∈ v e),card_map,card_attach]
    exact count ▸ degree i.val i.property
  · intro e f i j diff ei ej fi fj
    apply Subtype.ext
    apply point_pair_unique inj (fun a h => ?_) e.val e.property f.val f.property i.val j.val
      (fun q => diff (Subtype.ext q)) ((ident _ _).mp ei) ((ident _ _).mp ej)
      ((ident _ _).mp fi) ((ident _ _).mp fj)
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    exact ⟨t ⟨a,h⟩,(AffineMap.lineMap_apply_module _ _ _).trans (geom ⟨a,h⟩).2.symm⟩
  · intro M rows cols overlaps
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have fromPaper := dsw T S M k hk (fun e => (rows e).le) cols overlaps
      simpa only [Fintype.card_coe] using fromPaper

end TripleClosure
end

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R1_H4_R1_H2_R1.H1 :=
  TripleClosure.planar_H1_of_additive_design_rank RealDesign.additive_design_bound
