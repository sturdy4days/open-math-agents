import SharpSix

/-! Each of the six chosen nonvertical lines in the sharpness example
contains exactly four of the 21 points; every line joining distinct sample
points contains at most four. The determinant test uses integer coordinates
scaled by twelve. -/
namespace GainRows.SharpSix
open Finset

private def xi (i:I) : ℤ :=
  ![![612,96,192,354,472,483,507],![708,120,228,414,548,561,588],![804,144,288,474,632,639,675]] i.1 i.2
private def yi (i:I) : ℤ :=
  ![![468,132,264,300,400,384,417],![576,180,360,378,504,477,522],![684,228,444,456,604,570,624]] i.1 i.2

private def integerLine (a b:I) : Finset I :=
  univ.filter (fun p=>(xi b-xi a)*(yi p-yi a)=(xi p-xi a)*(yi b-yi a))

noncomputable def members (a b:I) : Finset I := by
  classical
  exact univ.filter (fun p=>(X b-X a)*(Y p-Y a)=(X p-X a)*(Y b-Y a))

private theorem scaled : (∀p:I,(xi p:ℚ)=12*Xq p) ∧ (∀p:I,(yi p:ℚ)=12*Yq p) := by decide +kernel

private theorem same (a b:I) : integerLine a b=members a b := by
  classical
  ext p
  simp only [integerLine,members,mem_filter,mem_univ,true_and]
  have hx (i:I) : (xi i:ℝ)=12*X i := by
    change (xi i:ℝ)=12*(Xq i:ℝ)
    exact_mod_cast scaled.1 i
  have hy (i:I) : (yi i:ℝ)=12*Y i := by
    change (yi i:ℝ)=12*(Yq i:ℝ)
    exact_mod_cast scaled.2 i
  have cast : (xi b-xi a)*(yi p-yi a)=(xi p-xi a)*(yi b-yi a) ↔
      ((xi b:ℝ)-xi a)*((yi p:ℝ)-yi a)=((xi p:ℝ)-xi a)*((yi b:ℝ)-yi a) := by
    norm_cast
  rw [cast]
  simp only [hx,hy]
  constructor <;> intro h <;> linarith only [h]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 6000 in
private theorem table :
    (∀a b:I,a≠b → (integerLine a b).card≤4) ∧
    (∀e:E,(integerLine (x e) (y e)).card=4) ∧
    (∀e f:E,integerLine (x e) (y e)=integerLine (x f) (y f) → e=f) := by decide +kernel

theorem four_rich :
    (∀a b:I,a≠b → (members a b).card≤4) ∧
    (∀e:E,(members (x e) (y e)).card=4) ∧
    Function.Injective (fun e=>members (x e) (y e)) := by
  rw [←show integerLine=members by funext a b;exact same a b]
  exact ⟨table.1,table.2.1,fun e f h=>table.2.2 e f h⟩

#print axioms four_rich
end GainRows.SharpSix
