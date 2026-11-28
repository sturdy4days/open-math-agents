import FeePredicates
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
namespace UnitChain
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
theorem row_383 (s : Fin 4) : rowOK s.val 383 := by fin_cases s <;> decide +kernel
theorem row_389 (s : Fin 4) : rowOK s.val 389 := by fin_cases s <;> decide +kernel
theorem row_397 (s : Fin 4) : rowOK s.val 397 := by fin_cases s <;> decide +kernel
theorem row_401 (s : Fin 4) : rowOK s.val 401 := by fin_cases s <;> decide +kernel
theorem row_409 (s : Fin 4) : rowOK s.val 409 := by fin_cases s <;> decide +kernel
theorem row_419 (s : Fin 4) : rowOK s.val 419 := by fin_cases s <;> decide +kernel
theorem row_421 (s : Fin 4) : rowOK s.val 421 := by fin_cases s <;> decide +kernel
theorem row_431 (s : Fin 4) : rowOK s.val 431 := by fin_cases s <;> decide +kernel
theorem row_433 (s : Fin 4) : rowOK s.val 433 := by fin_cases s <;> decide +kernel
end UnitChain
