import FeePredicates
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
namespace UnitChain
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
theorem row_227 (s : Fin 4) : rowOK s.val 227 := by fin_cases s <;> decide +kernel
theorem row_229 (s : Fin 4) : rowOK s.val 229 := by fin_cases s <;> decide +kernel
theorem row_233 (s : Fin 4) : rowOK s.val 233 := by fin_cases s <;> decide +kernel
theorem row_239 (s : Fin 4) : rowOK s.val 239 := by fin_cases s <;> decide +kernel
theorem row_241 (s : Fin 4) : rowOK s.val 241 := by fin_cases s <;> decide +kernel
theorem row_251 (s : Fin 4) : rowOK s.val 251 := by fin_cases s <;> decide +kernel
theorem row_257 (s : Fin 4) : rowOK s.val 257 := by fin_cases s <;> decide +kernel
theorem row_263 (s : Fin 4) : rowOK s.val 263 := by fin_cases s <;> decide +kernel
theorem row_269 (s : Fin 4) : rowOK s.val 269 := by fin_cases s <;> decide +kernel
end UnitChain
