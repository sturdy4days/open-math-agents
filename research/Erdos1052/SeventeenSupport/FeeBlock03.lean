import FeePredicates
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
namespace UnitChain
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
theorem row_127 (s : Fin 4) : rowOK s.val 127 := by fin_cases s <;> decide +kernel
theorem row_131 (s : Fin 4) : rowOK s.val 131 := by fin_cases s <;> decide +kernel
theorem row_137 (s : Fin 4) : rowOK s.val 137 := by fin_cases s <;> decide +kernel
theorem row_139 (s : Fin 4) : rowOK s.val 139 := by fin_cases s <;> decide +kernel
theorem row_149 (s : Fin 4) : rowOK s.val 149 := by fin_cases s <;> decide +kernel
theorem row_151 (s : Fin 4) : rowOK s.val 151 := by fin_cases s <;> decide +kernel
theorem row_157 (s : Fin 4) : rowOK s.val 157 := by fin_cases s <;> decide +kernel
theorem row_163 (s : Fin 4) : rowOK s.val 163 := by fin_cases s <;> decide +kernel
theorem row_167 (s : Fin 4) : rowOK s.val 167 := by fin_cases s <;> decide +kernel
end UnitChain
