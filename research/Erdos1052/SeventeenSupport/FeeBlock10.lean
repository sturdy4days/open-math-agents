import FeePredicates
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
namespace UnitChain
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
theorem row_491 (s : Fin 4) : rowOK s.val 491 := by fin_cases s <;> decide +kernel
theorem row_499 (s : Fin 4) : rowOK s.val 499 := by fin_cases s <;> decide +kernel
theorem row_503 (s : Fin 4) : rowOK s.val 503 := by fin_cases s <;> decide +kernel
theorem row_509 (s : Fin 4) : rowOK s.val 509 := by fin_cases s <;> decide +kernel
theorem row_521 (s : Fin 4) : rowOK s.val 521 := by fin_cases s <;> decide +kernel
theorem row_523 (s : Fin 4) : rowOK s.val 523 := by fin_cases s <;> decide +kernel
theorem row_541 (s : Fin 4) : rowOK s.val 541 := by fin_cases s <;> decide +kernel
theorem row_547 (s : Fin 4) : rowOK s.val 547 := by fin_cases s <;> decide +kernel
theorem row_557 (s : Fin 4) : rowOK s.val 557 := by fin_cases s <;> decide +kernel
end UnitChain
