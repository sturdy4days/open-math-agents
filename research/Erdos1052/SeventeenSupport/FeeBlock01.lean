import FeePredicates
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
namespace UnitChain
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
theorem row_41 (s : Fin 4) : rowOK s.val 41 := by fin_cases s <;> decide +kernel
theorem row_43 (s : Fin 4) : rowOK s.val 43 := by fin_cases s <;> decide +kernel
theorem row_47 (s : Fin 4) : rowOK s.val 47 := by fin_cases s <;> decide +kernel
theorem row_53 (s : Fin 4) : rowOK s.val 53 := by fin_cases s <;> decide +kernel
theorem row_59 (s : Fin 4) : rowOK s.val 59 := by fin_cases s <;> decide +kernel
theorem row_61 (s : Fin 4) : rowOK s.val 61 := by fin_cases s <;> decide +kernel
theorem row_67 (s : Fin 4) : rowOK s.val 67 := by fin_cases s <;> decide +kernel
theorem row_71 (s : Fin 4) : rowOK s.val 71 := by fin_cases s <;> decide +kernel
theorem row_73 (s : Fin 4) : rowOK s.val 73 := by fin_cases s <;> decide +kernel
end UnitChain
