import Caps
import RareChecks
import GridBasics
import Mathlib.Tactic.FieldSimp

namespace SevenForce

private theorem price_as_min (q : ℕ) : price q = min ((q:ℚ)/(q-1)) (1+(amt q:ℚ)/1000000) := rfl

/-- The table applies to any ordinary prime divisor of the successor, so the
choice of the greatest one in the terminal forest is permitted. -/
theorem price_edge {p q : ℕ} (hp : p.Prime) (pbig : 3<p) (hq : 3<q) (hd : 2*q ∣ p+1) :
    gain p * price p ≤ price q := by
  obtain ⟨t,ht⟩ := hd
  have hpos : 0<t := by by_contra! no; simp_all
  have hqle := Nat.le_mul_of_pos_right (2*q) hpos
  have hpp : (3:ℚ)<p := by exact_mod_cast pbig
  have hqq : (3:ℚ)<q := by exact_mod_cast hq
  have hsize : (2:ℚ)*q≤p+1 := by exact_mod_cast (show 2*q≤p+1 by omega)
  have hgp : (0:ℚ)≤gain p := by unfold gain; positivity
  have hdefault : gain p*price p ≤ (p+1:ℚ)/(p-1) := by
    calc _ ≤ ((p+1:ℚ)/p)*((p:ℚ)/(p-1)) := mul_le_mul_of_nonneg_left (price_le p) hgp
         _ = _ := div_mul_div_cancel₀ (by linarith : (p:ℚ)≠0)
  rw [price_as_min q]
  apply le_min
  · apply hdefault.trans
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  · have bounds : 2000000≤(p-1)*amt q ∨ (p+1)*(1000000+amt p)≤p*(1000000+amt q) := by
      by_cases cheap : 1000000≤amt q
      · left
        exact (show 2*1000000≤(p-1)*amt q from Nat.mul_le_mul (by omega) cheap)
      have data := rare_data hq (lt_of_not_ge cheap)
      by_cases large : 12≤t
      · left
        have h := Nat.mul_le_mul_left (2*q) large
        have hmul : 22*q ≤ p-1 := by omega
        calc 2000000 ≤ 22*91000 := by decide
             _ ≤ 22*(q*amt q) := Nat.mul_le_mul_left _ data.1
             _ = 22*q*amt q := (Nat.mul_assoc ..).symm
             _ ≤ _ := Nat.mul_le_mul_right _ hmul
      · have cert := data.2 ⟨t-1,by omega⟩
        change rareCandidate q (t-1+1) at cert
        rw [Nat.sub_add_cancel hpos] at cert
        unfold rareCandidate at cert
        rw [show 2*q*t-1=p by omega] at cert
        exact cert.imp_right fun h => h.resolve_right (not_not_intro hp)
    rcases bounds with h|h
    · apply hdefault.trans
      have h' : (2000000:ℚ)≤ ((p:ℚ)-1)*amt q := by simpa [Nat.cast_sub (show 1≤p by omega)] using (show (2000000:ℚ) ≤ ((p-1:ℕ):ℚ) * (amt q:ℚ) by exact_mod_cast h)
      apply (div_le_iff₀ (by linarith)).mpr
      nlinarith
    · have h' : ((p:ℚ)+1)*(1000000+amt p) ≤ (p:ℚ)*(1000000+amt q) := by exact_mod_cast h
      rw [price_as_min p]
      calc _ ≤ gain p*(1+(amt p:ℚ)/1000000) := mul_le_mul_of_nonneg_left (min_le_right ..) hgp
           _ ≤ _ := by
             unfold gain
             field_simp
             nlinarith

end SevenForce
