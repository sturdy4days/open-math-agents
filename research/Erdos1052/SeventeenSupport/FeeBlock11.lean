import FeePredicates
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
namespace UnitChain
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
theorem row_563 (s : Fin 4) : rowOK s.val 563 := by fin_cases s <;> decide +kernel
theorem row_569 (s : Fin 4) : rowOK s.val 569 := by fin_cases s <;> decide +kernel
theorem row_571 (s : Fin 4) : rowOK s.val 571 := by fin_cases s <;> decide +kernel
theorem row_577 (s : Fin 4) : rowOK s.val 577 := by fin_cases s <;> decide +kernel
theorem row_587 (s : Fin 4) : rowOK s.val 587 := by fin_cases s <;> decide +kernel
theorem row_593 (s : Fin 4) : rowOK s.val 593 := by fin_cases s <;> decide +kernel
theorem row_599 (s : Fin 4) : rowOK s.val 599 := by fin_cases s <;> decide +kernel
end UnitChain
