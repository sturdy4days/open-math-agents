import FeeChecks
import GridBasics
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

namespace UnitChain
open SevenForce
def price (s p : ℕ) : ℚ := min ((p:ℚ)/(p-1)) (1+(amt s p:ℚ)/1000000)
theorem price_one {p : ℕ} (s : ℕ) (big : 5<p) : 1≤price s p := by
  have pp : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
  apply le_min
  · exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  · exact le_add_of_nonneg_right (by positivity)
theorem price_le (s p : ℕ) : price s p ≤ (p:ℚ)/(p-1) := min_le_left .. 

theorem fee_edge {s p r : ℕ} (hs : s<4) (hp : p.Prime) (big : 5<p) (rp : r.Prime)
    (rbig : 5<r) (ne : r≠17) (allow : Allowed s p) (dv : 2*r ∣ p+1) : gain p*price s p≤price s r := by
  obtain ⟨t,eq⟩ := dv
  have tpos : 0<t := by by_contra! zero; simp_all
  have lower := Nat.le_mul_of_pos_right (2*r) tpos
  have pp : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
  have rr : (1:ℚ)<r := by exact_mod_cast (show 1<r by omega)
  have gap : (2:ℚ)*r≤p+1 := by exact_mod_cast (show 2*r≤p+1 by omega)
  have gpos : 0≤gain p := by unfold gain; positivity
  have universal : gain p*price s p ≤ ((p:ℚ)+1)/(p-1) := by
    calc
      _ ≤ gain p*((p:ℚ)/(p-1)) := mul_le_mul_of_nonneg_left (price_le _ _) gpos
      _ = _ := div_mul_div_cancel₀ (by linarith : (p:ℚ)≠0)
  apply le_min
  · apply universal.trans
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  · have checked : alternatives s p r := by
      by_cases hi : 600<r
      · left
        have fee : amt s r=1000000 := by simp [amt,hi]
        rw [fee]
        omega
      by_cases easy : 2000000≤(p-1)*amt s r
      · exact Or.inl easy
      have fa : 0<amt s r := by simp [amt,hi]
      have pt : p-1≤2000000/(amt s r) := (Nat.le_div_iff_mul_le fa).mpr (by omega)
      have mt : t ≤ (2000000/(amt s r)+3)/(2*r) := by
        apply (Nat.le_div_iff_mul_le (by positivity)).mpr
        rw [mul_comm]
        omega
      have hx := all_rows ⟨s,hs⟩ ⟨r,by omega⟩ rbig rp ne ⟨t,Nat.lt_succ_of_le mt⟩
      change alternatives s (2*r*t-1) r ∨ ¬Allowed s (2*r*t-1) ∨ ¬(2*r*t-1).Prime at hx
      rw [show 2*r*t-1=p by omega] at hx
      exact hx.resolve_right (fun bad => bad.elim (fun b=>b allow) (fun b=>b hp))
    rcases checked with first|second
    · apply universal.trans
      have v : (2000000:ℚ)≤((p:ℚ)-1)*amt s r := by
        simpa [Nat.cast_sub (show 1≤p by omega)] using (show (2000000:ℚ)≤((p-1:ℕ):ℚ)*amt s r by exact_mod_cast first)
      apply (div_le_iff₀ (by linarith)).mpr
      nlinarith
    · have v : ((p:ℚ)+1)*(1000000+amt s p)≤p*(1000000+(amt s r:ℚ)) := by exact_mod_cast second
      calc
        _ ≤ gain p*(1+(amt s p:ℚ)/1000000) := mul_le_mul_of_nonneg_left (min_le_right ..) gpos
        _ ≤ _ := by unfold gain; field_simp; nlinarith
end UnitChain
