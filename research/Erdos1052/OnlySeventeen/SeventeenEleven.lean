import AtlasExclusion
import SeventeenResidues

namespace PrimeAtlas
open Finset PrimeCore CoreTwoFive SevenForce

private theorem no_four (f : ℕ) {S : Finset ℕ} (h : PrimeCore.Kernel 4 17 f S) (hf : 2≤f) : False := by
  have e := PrimeCore.ledger (l:=2) h
  simp [show CoreTwoFive.val 2 2=1 by decide +kernel,show CoreTwoFive.val 2 3=0 by decide +kernel,
    PrimeCore.qval h (by decide : 2≠17),PrimeCore.small_out h (by decide : 2≤5)] at e
  have odd : Odd (17^f) := (by decide : Odd 17).pow
  obtain ⟨k,hk⟩ := odd
  have v : 0<CoreTwoFive.val 2 (17^f+1) := Nat.prime_two.factorization_pos_of_dvd (by positivity) ⟨k+1,by omega⟩
  have ct : S.card≤spend 2 S := by
    calc
      _ = ∑_p∈S,1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro p mp
        exact Nat.prime_two.factorization_pos_of_dvd (by omega) (odd_two_succ (h.ordinary _ mp).1 (h.ordinary _ mp).2.1)
  have c : S.card≤2 := by omega
  have gain_le (p : ℕ) (mp : p∈S) : gain p≤8/7 := by
    obtain ⟨pr,big,_⟩ := h.ordinary _ mp
    have pp : 7≤p := by
      by_contra! no
      obtain rfl : p=6 := by omega
      norm_num at pr
    have r : (7:ℚ)≤p := by exact_mod_cast pp
    unfold gain; apply (div_le_iff₀ (by linarith)).mpr; linarith
  have g := prod_le_prod (fun p _ => by unfold gain; positivity) gain_le
  simp only [prod_const] at g
  have cc := (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤8/7) c)
  have upper : (∏p∈S,gain p)<131/100 := (g.trans cc).trans_lt (by norm_num)
  exact PrimeCore.apply_ratio h (le_refl 4) (le_refl 17) (by decide) hf upper (by norm_num [factor])

theorem coefficient_seventeen : gridCap 17 < 1365/1000 := by
  have eq : rows 17 13 = 136333270 := by decide +kernel
  unfold gridCap
  rw [eq]
  decide +kernel

theorem seventeen_eleven {a f : ℕ} {S : Finset ℕ} (h : PrimeCore.Kernel a 17 f S) (hf : 2≤f) : 11∈S := by
  by_contra no
  have badC : (∏p∈PrimeCore.bad 17 S,cost p)≤1055/1000 := by
    have c := PrimeCore.count_bad h
    have e := PrimeCore.ledger_three h
    by_cases em : PrimeCore.bad 17 S=∅
    · simp [em]; norm_num
    obtain ⟨p,hp⟩ := card_eq_one.mp (by have := card_pos.mpr (nonempty_iff_ne_empty.mpr em); omega : (PrimeCore.bad 17 S).card=1)
    have mp : p∈PrimeCore.bad 17 S := hp ▸ mem_singleton_self p
    have ps := PrimeCore.bad_sub _ _ mp
    obtain ⟨pr,big,ne⟩ := h.ordinary _ ps
    rw [hp,prod_singleton]
    exact bad_wallet_le_except big pr (PrimeCore.bad_residue h mp) (fun eq => no (eq ▸ ps)) ne
  have ha : 5≤a := by
    have lt := PrimeCore.at_least_two h
    have e := PrimeCore.excluded_two_six h
    have e' := excluded_three_ten h
    have n4 : a≠4 := by rintro rfl; exact no_four f h hf
    omega
  have g := (gain_bound h badC (by norm_num)).trans
    (mul_lt_mul_of_pos_right coefficient_seventeen (by norm_num))
  exact PrimeCore.apply_ratio h ha (le_refl 17) (by decide) hf g (by norm_num [factor])

theorem seventeen_exponents {a f : ℕ} {S : Finset ℕ} (h : PrimeCore.Kernel a 17 f S) (hf : 2≤f) :
    12≤a ∧ a%8=4 ∧ 4≤f ∧ f%4=0 := by
  obtain ⟨ra,rf⟩ := seventeen_residues h (seventeen_eleven h hf)
  have ne4 : a≠4 := by rintro rfl; exact no_four f h hf
  omega

end PrimeAtlas
