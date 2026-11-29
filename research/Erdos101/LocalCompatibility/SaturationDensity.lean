import PairCompetition
import SecantSlack

/-! In the feasible density regime, eligible points force fully occupied basis secants. -/

namespace BasisCapacity
open EuclideanGeometry Finset SecantSupply
open scoped Classical

theorem saturated_pair_budget {W B : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (BW:B⊆W) (cap:NonCollinearFor 5 (W:Set ℝ²)) (support:rows W B A) :
    let e := (eligible W B).card
    12*A.card + 2*(saturatedPairs W B).card ≤ e*(e-1) := by
  exact pair_competition _ BW cap support (filter_subset ..) (fun _ hs=>(mem_filter.mp hs).2)

theorem saturated_density_of_counts {w b a C e D : ℕ} {η : ℝ}
    (hη:0<η) (hw:0<w) (small:(b:ℝ)^2 ≤ (C:ℝ)*w) (dense:η*(w:ℝ)^2≤a)
    (pack:12*a≤e*(e-1)) (count:2*e≤b.choose 2+D) :
    (2*Real.sqrt (12*η) - (C:ℝ)/2)*(w:ℝ) < D := by
  have wp : (0:ℝ)<w := by exact_mod_cast hw
  have ap : 0 < a := by
    have : (0:ℝ)<a := lt_of_lt_of_le (mul_pos hη (sq_pos_of_pos wp)) dense
    exact_mod_cast this
  have ep : 0<e := by
    by_contra! h
    have : e=0 := by omega
    have zero : 12*a ≤ 0 := by simpa only [this,Nat.zero_mul] using pack
    omega
  have st : 12*a < e^2 := pack.trans_lt
    (by simpa [pow_two] using Nat.mul_lt_mul_of_pos_left (show e-1<e by omega) ep)
  have stR : 12*(a:ℝ)<(e:ℝ)^2 := by exact_mod_cast st
  have hs := Real.sq_sqrt (by positivity : (0:ℝ)≤12*η)
  have eq : (Real.sqrt (12*η)*(w:ℝ))^2 = (12*η)*(w:ℝ)^2 := by rw [mul_pow,hs]
  have lower : Real.sqrt (12*η)*(w:ℝ)<(e:ℝ) := by
    by_contra! no
    have sq := pow_le_pow_left₀ (by positivity : (0:ℝ)≤e) no 2
    rw [eq] at sq
    nlinarith
  have two : 2*(b.choose 2) ≤ b*b := by
    rw [Nat.choose_two_right]
    have := Nat.mul_div_le (b*(b-1)) 2
    have := Nat.mul_le_mul_left b (Nat.sub_le b 1)
    omega
  have budget : 2*((b.choose 2:ℕ):ℝ) ≤ (C:ℝ)*w :=
    (by exact_mod_cast two : 2*((b.choose 2:ℕ):ℝ)≤b*b).trans (by simpa [pow_two] using small)
  have slack : 2*(e:ℝ) ≤ (b.choose 2:ℕ) + (D:ℝ) := by
    exact_mod_cast count
  nlinarith

theorem saturated_density {W B : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    {C : ℕ} {η : ℝ} (hη:0<η) (hw:0<W.card) (cap:NonCollinearFor 5 (W:Set ℝ²))
    (BW:B⊆W) (small:(B.card:ℝ)^2 ≤ (C:ℝ)*W.card)
    (dense:η*(W.card:ℝ)^2 ≤ A.card) (support:rows W B A) :
    (2*Real.sqrt (12*η) - (C:ℝ)/2)*(W.card:ℝ) < (saturatedPairs W B).card := by
  exact saturated_density_of_counts hη hw small dense (selected_budgets BW cap support).2
    (eligible_slack BW cap)

theorem positive_saturated_density {C : ℕ} {η : ℝ} (hη:0<η) (h:(C:ℝ)^2<192*η) :
    0 < 2*Real.sqrt (12*η)-(C:ℝ)/2 := by
  by_contra! no
  have hk : 4*Real.sqrt (12*η) ≤ (C:ℝ) := by linarith
  have sq := pow_le_pow_left₀ (by positivity : 0≤4*Real.sqrt (12*η)) hk 2
  have hs := Real.sq_sqrt (by positivity : (0:ℝ)≤12*η)
  nlinarith

#print axioms saturated_pair_budget
#print axioms saturated_density
#print axioms positive_saturated_density
end BasisCapacity
