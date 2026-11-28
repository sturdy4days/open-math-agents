import FeePredicates
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
namespace UnitChain
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
theorem row_271 (s : Fin 4) : rowOK s.val 271 := by fin_cases s <;> decide +kernel
theorem row_277 (s : Fin 4) : rowOK s.val 277 := by fin_cases s <;> decide +kernel
theorem row_281 (s : Fin 4) : rowOK s.val 281 := by fin_cases s <;> decide +kernel
theorem row_283 (s : Fin 4) : rowOK s.val 283 := by fin_cases s <;> decide +kernel
theorem row_293 (s : Fin 4) : rowOK s.val 293 := by fin_cases s <;> decide +kernel
theorem row_307 (s : Fin 4) : rowOK s.val 307 := by fin_cases s <;> decide +kernel
theorem row_311 (s : Fin 4) : rowOK s.val 311 := by fin_cases s <;> decide +kernel
theorem row_313 (s : Fin 4) : rowOK s.val 313 := by fin_cases s <;> decide +kernel
theorem row_317 (s : Fin 4) : rowOK s.val 317 := by fin_cases s <;> decide +kernel
end UnitChain
