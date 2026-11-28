import FeePredicates
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
namespace UnitChain
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
theorem row_7 (s : Fin 4) : rowOK s.val 7 := by fin_cases s <;> decide +kernel
theorem row_11 (s : Fin 4) : rowOK s.val 11 := by fin_cases s <;> decide +kernel
theorem row_13 (s : Fin 4) : rowOK s.val 13 := by fin_cases s <;> decide +kernel
theorem row_19 (s : Fin 4) : rowOK s.val 19 := by fin_cases s <;> decide +kernel
theorem row_23 (s : Fin 4) : rowOK s.val 23 := by fin_cases s <;> decide +kernel
theorem row_29 (s : Fin 4) : rowOK s.val 29 := by fin_cases s <;> decide +kernel
theorem row_31 (s : Fin 4) : rowOK s.val 31 := by fin_cases s <;> decide +kernel
theorem row_37 (s : Fin 4) : rowOK s.val 37 := by fin_cases s <;> decide +kernel
end UnitChain
