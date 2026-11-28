import FeePredicates
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
namespace UnitChain
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
theorem row_331 (s : Fin 4) : rowOK s.val 331 := by fin_cases s <;> decide +kernel
theorem row_337 (s : Fin 4) : rowOK s.val 337 := by fin_cases s <;> decide +kernel
theorem row_347 (s : Fin 4) : rowOK s.val 347 := by fin_cases s <;> decide +kernel
theorem row_349 (s : Fin 4) : rowOK s.val 349 := by fin_cases s <;> decide +kernel
theorem row_353 (s : Fin 4) : rowOK s.val 353 := by fin_cases s <;> decide +kernel
theorem row_359 (s : Fin 4) : rowOK s.val 359 := by fin_cases s <;> decide +kernel
theorem row_367 (s : Fin 4) : rowOK s.val 367 := by fin_cases s <;> decide +kernel
theorem row_373 (s : Fin 4) : rowOK s.val 373 := by fin_cases s <;> decide +kernel
theorem row_379 (s : Fin 4) : rowOK s.val 379 := by fin_cases s <;> decide +kernel
end UnitChain
