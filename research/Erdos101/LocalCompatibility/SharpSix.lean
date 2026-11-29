import LocalLabels

/-! Six is the optimal subfamily bound for abstract affine labels even when
the parameters come from injectively embedded, nonvertical planar triples.
Every proper subfamily is tested on the same twenty-one vertices. -/
namespace GainRows.SharpSix
open Finset
abbrev I := Fin 3 × Fin 7
abbrev E := Fin 3 × Bool

def Xq (i:I) : ℚ := ![![51,8,16,59/2,118/3,161/4,169/4],![59,10,19,69/2,137/3,187/4,49],![67,12,24,79/2,158/3,213/4,225/4]] i.1 i.2
def Yq (i:I) : ℚ := ![![39,11,22,25,100/3,32,139/4],![48,15,30,63/2,42,159/4,87/2],![57,19,37,38,151/3,95/2,52]] i.1 i.2
def X (i:I) : ℝ := Xq i
def Y (i:I) : ℝ := Yq i
def x (e:E) : I := (e.1,0)
def y (e:E) : I := (e.1,if e.2 then 2 else 1)
def z (e:E) : I := (e.1,if e.2 then 4 else 3)
def tq (e:E) : ℚ := if e.2 then 1/3 else 1/2
def t (e:E) : ℝ := tq e

/-- Removing a triple with first index 0, 1, or 2 makes the remaining
specified pole points lie respectively on x+y=1, x=0, or y=0. -/
def trial (i:Fin 3) : Fin 3→ℚ := ![![-1,1,1],![0,1,0],![0,0,1]] i
def value (a:Fin 3→ℚ) (i:I) : ℚ := a 0+Xq i*a 1+Yq i*a 2

private theorem position_table :
    Function.Injective (fun i:I=>(Xq i,Yq i)) ∧
    (∀e:E,Xq (x e)≠Xq (y e)) ∧
    (∀e:E,Xq (z e)=(1-tq e)*Xq (x e)+tq e*Xq (y e)) ∧
    (∀e:E,Yq (z e)=(1-tq e)*Yq (x e)+tq e*Yq (y e)) := by
  change (∀a b:I,(Xq a,Yq a)=(Xq b,Yq b) → a=b) ∧ _
  decide +kernel

private theorem proper_table :
    (∀j:Fin 3,∀i:I,value (trial j) i≠0) ∧
    (∀g e:E,value (trial g.1) (z e) =
      (1-tq e)*value (trial g.1) (x e)+tq e*value (trial g.1) (y e)) ∧
    (∀g e f:E,e≠g → f≠g → x e=x f →
      tq e*value (trial g.1) (y e)*value (trial g.1) (z f)=
      tq f*value (trial g.1) (y f)*value (trial g.1) (z e)) := by decide +kernel

theorem geometric :
    Function.Injective (fun i:I=>(X i,Y i)) ∧ (∀e:E,X (x e)≠X (y e)) ∧
    Interpolates univ x y z t X ∧ Interpolates univ x y z t Y := by
  obtain ⟨inj,nv,hx,hy⟩:=position_table
  refine ⟨?_,?_,?_,?_⟩
  · intro a b eq
    apply inj
    apply Prod.ext
    · have h : (Xq a:ℝ)=(Xq b:ℝ) := congrArg Prod.fst eq
      exact_mod_cast h
    · have h : (Yq a:ℝ)=(Yq b:ℝ) := congrArg Prod.snd eq
      exact_mod_cast h
  · intro e eq
    change (Xq (x e):ℝ)=(Xq (y e):ℝ) at eq
    exact nv e (by exact_mod_cast eq)
  · intro e _
    change (Xq (z e):ℝ)=(1-(tq e:ℝ))*(Xq (x e):ℝ)+(tq e:ℝ)*(Xq (y e):ℝ)
    exact_mod_cast hx e
  · intro e _
    change (Yq (z e):ℝ)=(1-(tq e:ℝ))*(Yq (x e):ℝ)+(tq e:ℝ)*(Yq (y e):ℝ)
    exact_mod_cast hy e

theorem proper_subfamilies (U:Finset E) (proper:U≠univ) :
    Fits U (affineEval X Y) x y z t := by
  have ex : ∃g,g∉U := by
    by_contra! all
    exact proper (Finset.eq_univ_iff_forall.mpr all)
  obtain ⟨g,missing⟩:=ex
  let v (j:Fin 3):ℝ := trial g.1 j
  have same (i:I) : affineEval X Y i v=(value (trial g.1) i:ℝ) := by
    simp [affine_eval_apply,v,value,X,Y]
  refine ⟨v,?_,?_,?_⟩
  · intro i
    rw [same]
    exact_mod_cast proper_table.1 g.1 i
  · intro e _
    simp only [same,t]
    exact_mod_cast proper_table.2.1 g e
  · intro e he f hf eq
    have ne:e≠g:=fun h=>missing (h ▸ he)
    have nf:f≠g:=fun h=>missing (h ▸ hf)
    simp only [same,t]
    exact_mod_cast proper_table.2.2 g e f ne nf eq

theorem entire_family_fails : ¬Fits univ (affineEval X Y) x y z t := by
  rintro ⟨v,nz,interp,comp⟩
  have eq:= (pair_iff interp nz).1 comp
  have pole (i:Fin 3) := eq (i,false) (mem_univ _) (i,true) (mem_univ _) rfl
  have xt : ∀i:Fin 3,Xq (y (i,true))=2*Xq (y (i,false))-(if i=1 then 1 else 0) := by decide +kernel
  have yt : ∀i:Fin 3,Yq (y (i,true))=2*Yq (y (i,false))-(if i=2 then 1 else 0) := by decide +kernel
  have vanish (i:Fin 3) : v 0+(if i=1 then 1 else 0)*v 1+(if i=2 then 1 else 0)*v 2=0 := by
    have px : X (y (i,true))=2*X (y (i,false))-(if i=1 then 1 else 0) := by
      by_cases e:i=1 <;> simpa [X,e] using congrArg (fun q:ℚ=>(q:ℝ)) (xt i)
    have py : Y (y (i,true))=2*Y (y (i,false))-(if i=2 then 1 else 0) := by
      by_cases e:i=2 <;> simpa [Y,e] using congrArg (fun q:ℚ=>(q:ℝ)) (yt i)
    have h:=pole i
    simp only [affine_eval_apply,px,py] at h
    norm_num [t,tq] at h
    linear_combination 6*h
  have a:=vanish 0
  have b:=vanish 1
  have c:=vanish 2
  norm_num [show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠2 by decide,show (2:Fin 3)≠1 by decide] at a b c
  have h1 : v 1=0 := by linarith only [a,b]
  have h2 : v 2=0 := by linarith only [a,c]
  have zero : v=0 := by
    funext i
    fin_cases i
    · exact a
    · exact h1
    · exact h2
  exact nz (0,0) (by rw [zero,map_zero])

def uq (i:I) : ℚ := if i.2=2 then 2 else if i.2=4 then 4/3 else 1

/-- Unrestricted point labels do work on all six triples. -/
theorem unrestricted_works : Fits univ coord x y z t := by
  have data : (∀i:I,uq i≠0) ∧
      (∀e:E,uq (z e)=(1-tq e)*uq (x e)+tq e*uq (y e)) ∧
      (∀e f:E,x e=x f → tq e*uq (y e)*uq (z f)=tq f*uq (y f)*uq (z e)) := by decide +kernel
  let v (i:I):ℝ:=uq i
  refine ⟨v,?_,?_,?_⟩
  · intro i
    change (uq i:ℝ)≠0
    exact_mod_cast data.1 i
  · intro e _
    change (uq (z e):ℝ)=(1-(tq e:ℝ))*(uq (x e):ℝ)+(tq e:ℝ)*(uq (y e):ℝ)
    exact_mod_cast data.2.1 e
  · intro e _ f _ h
    change (tq e:ℝ)*(uq (y e):ℝ)*(uq (z f):ℝ)=(tq f:ℝ)*(uq (y f):ℝ)*(uq (z e):ℝ)
    exact_mod_cast data.2.2 e f h

#print axioms unrestricted_works
#print axioms geometric
#print axioms proper_subfamilies
#print axioms entire_family_fails
end GainRows.SharpSix
