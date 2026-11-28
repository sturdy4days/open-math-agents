import FeePredicates
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
namespace UnitChain
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
theorem row_173 (s : Fin 4) : rowOK s.val 173 := by fin_cases s <;> decide +kernel
theorem row_179 (s : Fin 4) : rowOK s.val 179 := by fin_cases s <;> decide +kernel
theorem row_181 (s : Fin 4) : rowOK s.val 181 := by fin_cases s <;> decide +kernel
theorem row_191 (s : Fin 4) : rowOK s.val 191 := by fin_cases s <;> decide +kernel
theorem row_193 (s : Fin 4) : rowOK s.val 193 := by fin_cases s <;> decide +kernel
theorem row_197 (s : Fin 4) : rowOK s.val 197 := by fin_cases s <;> decide +kernel
theorem row_199 (s : Fin 4) : rowOK s.val 199 := by fin_cases s <;> decide +kernel
theorem row_211 (s : Fin 4) : rowOK s.val 211 := by fin_cases s <;> decide +kernel
theorem row_223 (s : Fin 4) : rowOK s.val 223 := by fin_cases s <;> decide +kernel
end UnitChain
