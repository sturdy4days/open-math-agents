import FeePredicates
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
namespace UnitChain
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
theorem row_79 (s : Fin 4) : rowOK s.val 79 := by fin_cases s <;> decide +kernel
theorem row_83 (s : Fin 4) : rowOK s.val 83 := by fin_cases s <;> decide +kernel
theorem row_89 (s : Fin 4) : rowOK s.val 89 := by fin_cases s <;> decide +kernel
theorem row_97 (s : Fin 4) : rowOK s.val 97 := by fin_cases s <;> decide +kernel
theorem row_101 (s : Fin 4) : rowOK s.val 101 := by fin_cases s <;> decide +kernel
theorem row_103 (s : Fin 4) : rowOK s.val 103 := by fin_cases s <;> decide +kernel
theorem row_107 (s : Fin 4) : rowOK s.val 107 := by fin_cases s <;> decide +kernel
theorem row_109 (s : Fin 4) : rowOK s.val 109 := by fin_cases s <;> decide +kernel
theorem row_113 (s : Fin 4) : rowOK s.val 113 := by fin_cases s <;> decide +kernel
end UnitChain
