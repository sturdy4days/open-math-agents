import FeePredicates
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
namespace UnitChain
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
theorem row_439 (s : Fin 4) : rowOK s.val 439 := by fin_cases s <;> decide +kernel
theorem row_443 (s : Fin 4) : rowOK s.val 443 := by fin_cases s <;> decide +kernel
theorem row_449 (s : Fin 4) : rowOK s.val 449 := by fin_cases s <;> decide +kernel
theorem row_457 (s : Fin 4) : rowOK s.val 457 := by fin_cases s <;> decide +kernel
theorem row_461 (s : Fin 4) : rowOK s.val 461 := by fin_cases s <;> decide +kernel
theorem row_463 (s : Fin 4) : rowOK s.val 463 := by fin_cases s <;> decide +kernel
theorem row_467 (s : Fin 4) : rowOK s.val 467 := by fin_cases s <;> decide +kernel
theorem row_479 (s : Fin 4) : rowOK s.val 479 := by fin_cases s <;> decide +kernel
theorem row_487 (s : Fin 4) : rowOK s.val 487 := by fin_cases s <;> decide +kernel
end UnitChain
