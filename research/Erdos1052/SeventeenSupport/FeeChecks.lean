import Mathlib.Tactic.IntervalCases
import FeeBlock00
import FeeBlock01
import FeeBlock02
import FeeBlock03
import FeeBlock04
import FeeBlock05
import FeeBlock06
import FeeBlock07
import FeeBlock08
import FeeBlock09
import FeeBlock10
import FeeBlock11

namespace UnitChain
private def primes : List ℕ := [7,11,13,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599]

private theorem rows_at (s : Fin 4) : ∀r∈primes,rowOK s.val r := by
  intro r h
  simp only [primes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_7 s
  · exact row_11 s
  · exact row_13 s
  · exact row_19 s
  · exact row_23 s
  · exact row_29 s
  · exact row_31 s
  · exact row_37 s
  · exact row_41 s
  · exact row_43 s
  · exact row_47 s
  · exact row_53 s
  · exact row_59 s
  · exact row_61 s
  · exact row_67 s
  · exact row_71 s
  · exact row_73 s
  · exact row_79 s
  · exact row_83 s
  · exact row_89 s
  · exact row_97 s
  · exact row_101 s
  · exact row_103 s
  · exact row_107 s
  · exact row_109 s
  · exact row_113 s
  · exact row_127 s
  · exact row_131 s
  · exact row_137 s
  · exact row_139 s
  · exact row_149 s
  · exact row_151 s
  · exact row_157 s
  · exact row_163 s
  · exact row_167 s
  · exact row_173 s
  · exact row_179 s
  · exact row_181 s
  · exact row_191 s
  · exact row_193 s
  · exact row_197 s
  · exact row_199 s
  · exact row_211 s
  · exact row_223 s
  · exact row_227 s
  · exact row_229 s
  · exact row_233 s
  · exact row_239 s
  · exact row_241 s
  · exact row_251 s
  · exact row_257 s
  · exact row_263 s
  · exact row_269 s
  · exact row_271 s
  · exact row_277 s
  · exact row_281 s
  · exact row_283 s
  · exact row_293 s
  · exact row_307 s
  · exact row_311 s
  · exact row_313 s
  · exact row_317 s
  · exact row_331 s
  · exact row_337 s
  · exact row_347 s
  · exact row_349 s
  · exact row_353 s
  · exact row_359 s
  · exact row_367 s
  · exact row_373 s
  · exact row_379 s
  · exact row_383 s
  · exact row_389 s
  · exact row_397 s
  · exact row_401 s
  · exact row_409 s
  · exact row_419 s
  · exact row_421 s
  · exact row_431 s
  · exact row_433 s
  · exact row_439 s
  · exact row_443 s
  · exact row_449 s
  · exact row_457 s
  · exact row_461 s
  · exact row_463 s
  · exact row_467 s
  · exact row_479 s
  · exact row_487 s
  · exact row_491 s
  · exact row_499 s
  · exact row_503 s
  · exact row_509 s
  · exact row_521 s
  · exact row_523 s
  · exact row_541 s
  · exact row_547 s
  · exact row_557 s
  · exact row_563 s
  · exact row_569 s
  · exact row_571 s
  · exact row_577 s
  · exact row_587 s
  · exact row_593 s
  · exact row_599 s

private def covers (k : ℕ) : Prop := k∈primes ∨ ¬k.Prime ∨ k≤5 ∨ k=17 ∨ 600<k
private instance (k : ℕ) : Decidable (covers k) := by unfold covers; infer_instance

private theorem cover_0 : ∀i:Fin 20,covers (0+i.val) := by decide +kernel
private theorem cover_1 : ∀i:Fin 20,covers (20+i.val) := by decide +kernel
private theorem cover_2 : ∀i:Fin 20,covers (40+i.val) := by decide +kernel
private theorem cover_3 : ∀i:Fin 20,covers (60+i.val) := by decide +kernel
private theorem cover_4 : ∀i:Fin 20,covers (80+i.val) := by decide +kernel
private theorem cover_5 : ∀i:Fin 20,covers (100+i.val) := by decide +kernel
private theorem cover_6 : ∀i:Fin 20,covers (120+i.val) := by decide +kernel
private theorem cover_7 : ∀i:Fin 20,covers (140+i.val) := by decide +kernel
private theorem cover_8 : ∀i:Fin 20,covers (160+i.val) := by decide +kernel
private theorem cover_9 : ∀i:Fin 20,covers (180+i.val) := by decide +kernel
private theorem cover_10 : ∀i:Fin 20,covers (200+i.val) := by decide +kernel
private theorem cover_11 : ∀i:Fin 20,covers (220+i.val) := by decide +kernel
private theorem cover_12 : ∀i:Fin 20,covers (240+i.val) := by decide +kernel
private theorem cover_13 : ∀i:Fin 20,covers (260+i.val) := by decide +kernel
private theorem cover_14 : ∀i:Fin 20,covers (280+i.val) := by decide +kernel
private theorem cover_15 : ∀i:Fin 20,covers (300+i.val) := by decide +kernel
private theorem cover_16 : ∀i:Fin 20,covers (320+i.val) := by decide +kernel
private theorem cover_17 : ∀i:Fin 20,covers (340+i.val) := by decide +kernel
private theorem cover_18 : ∀i:Fin 20,covers (360+i.val) := by decide +kernel
private theorem cover_19 : ∀i:Fin 20,covers (380+i.val) := by decide +kernel
private theorem cover_20 : ∀i:Fin 20,covers (400+i.val) := by decide +kernel
private theorem cover_21 : ∀i:Fin 20,covers (420+i.val) := by decide +kernel
private theorem cover_22 : ∀i:Fin 20,covers (440+i.val) := by decide +kernel
private theorem cover_23 : ∀i:Fin 20,covers (460+i.val) := by decide +kernel
private theorem cover_24 : ∀i:Fin 20,covers (480+i.val) := by decide +kernel
private theorem cover_25 : ∀i:Fin 20,covers (500+i.val) := by decide +kernel
private theorem cover_26 : ∀i:Fin 20,covers (520+i.val) := by decide +kernel
private theorem cover_27 : ∀i:Fin 20,covers (540+i.val) := by decide +kernel
private theorem cover_28 : ∀i:Fin 20,covers (560+i.val) := by decide +kernel
private theorem cover_29 : ∀i:Fin 20,covers (580+i.val) := by decide +kernel
private theorem cover_30 : ∀i:Fin 20,covers (600+i.val) := by decide +kernel
theorem all_rows (s : Fin 4) (r : Fin 601) (big : 5<r.val) (pr : r.val.Prime) (ne : r.val≠17) : rowOK s.val r.val := by
  apply rows_at
  let i : Fin 20 := ⟨r.val%20,Nat.mod_lt _ (by decide)⟩
  have eq : r.val=20*(r.val/20)+i.val := by dsimp [i]; omega
  generalize hb : r.val/20=b at eq
  have cut : b≤30 := by omega
  have v : covers r.val := by
    rw [eq]
    interval_cases b
    · exact cover_0 i
    · exact cover_1 i
    · exact cover_2 i
    · exact cover_3 i
    · exact cover_4 i
    · exact cover_5 i
    · exact cover_6 i
    · exact cover_7 i
    · exact cover_8 i
    · exact cover_9 i
    · exact cover_10 i
    · exact cover_11 i
    · exact cover_12 i
    · exact cover_13 i
    · exact cover_14 i
    · exact cover_15 i
    · exact cover_16 i
    · exact cover_17 i
    · exact cover_18 i
    · exact cover_19 i
    · exact cover_20 i
    · exact cover_21 i
    · exact cover_22 i
    · exact cover_23 i
    · exact cover_24 i
    · exact cover_25 i
    · exact cover_26 i
    · exact cover_27 i
    · exact cover_28 i
    · exact cover_29 i
    · exact cover_30 i
  rcases v with yes|no|small|same|large
  · exact yes
  · exact (no pr).elim
  · omega
  · exact (ne same).elim
  · omega
end UnitChain
