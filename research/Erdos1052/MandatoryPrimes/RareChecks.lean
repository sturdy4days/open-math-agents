import RawCaps
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.FinCases

namespace SevenForce

def amt (q : ℕ) := max 401 (rawCap q)

def rareCandidate (q t : ℕ) : Prop :=
  let p := 2*q*t-1
  2000000 ≤ (p-1)*amt q ∨ (p+1)*(1000000+amt p) ≤ p*(1000000+amt q) ∨ ¬p.Prime

instance (q t : ℕ) : Decidable (rareCandidate q t) := by unfold rareCandidate; infer_instance

def rareRow (q : ℕ) : Prop := 3<q → amt q<1000000 →
  91000≤q*amt q ∧ ∀ i : Fin 11, rareCandidate q (i.val+1)

instance (q : ℕ) : Decidable (rareRow q) := by unfold rareRow; infer_instance

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
private theorem block0 : ∀ i : Fin 50, rareRow (0+i.val) := by decide +kernel
private theorem block1 : ∀ i : Fin 50, rareRow (50+i.val) := by decide +kernel
private theorem block2 : ∀ i : Fin 50, rareRow (100+i.val) := by decide +kernel
private theorem block3 : ∀ i : Fin 50, rareRow (150+i.val) := by decide +kernel
private theorem block4 : ∀ i : Fin 50, rareRow (200+i.val) := by decide +kernel
private theorem block5 : ∀ i : Fin 50, rareRow (250+i.val) := by decide +kernel
private theorem block6 : ∀ i : Fin 50, rareRow (300+i.val) := by decide +kernel
private theorem block7 : ∀ i : Fin 50, rareRow (350+i.val) := by decide +kernel
private theorem block8 : ∀ i : Fin 50, rareRow (400+i.val) := by decide +kernel
private theorem block9 : ∀ i : Fin 50, rareRow (450+i.val) := by decide +kernel
private theorem block10 : ∀ i : Fin 50, rareRow (500+i.val) := by decide +kernel
private theorem block11 : ∀ i : Fin 50, rareRow (550+i.val) := by decide +kernel
private theorem block12 : ∀ i : Fin 50, rareRow (600+i.val) := by decide +kernel
private theorem block13 : ∀ i : Fin 50, rareRow (650+i.val) := by decide +kernel
private theorem block14 : ∀ i : Fin 50, rareRow (700+i.val) := by decide +kernel
private theorem block15 : ∀ i : Fin 50, rareRow (750+i.val) := by decide +kernel
private theorem block16 : ∀ i : Fin 50, rareRow (800+i.val) := by decide +kernel
private theorem block17 : ∀ i : Fin 50, rareRow (850+i.val) := by decide +kernel
private theorem block18 : ∀ i : Fin 50, rareRow (900+i.val) := by decide +kernel
private theorem block19 : ∀ i : Fin 50, rareRow (950+i.val) := by decide +kernel
private theorem block20 : ∀ i : Fin 50, rareRow (1000+i.val) := by decide +kernel

private theorem grid (a : Fin 21) : ∀ i : Fin 50, rareRow (50*a.val+i.val) := by
  fin_cases a
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20

theorem rare_data {q : ℕ} (hq : 3<q) (hcap : amt q<1000000) :
    91000≤q*amt q ∧ ∀ i : Fin 11, rareCandidate q (i.val+1) := by
  have hbound : q<1000 := by
    by_contra! large
    have eq : rawCap q=1000000 := by
      unfold rawCap
      repeat' first | rw [if_neg (by omega)]
    simp [amt,eq] at hcap
  have h := grid ⟨q/50,by omega⟩ ⟨q%50,by omega⟩
  change rareRow (50*(q/50)+q%50) at h
  rw [Nat.div_add_mod] at h
  exact h hq hcap

end SevenForce
