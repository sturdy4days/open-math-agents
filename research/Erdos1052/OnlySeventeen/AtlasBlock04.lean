import AtlasCheck
namespace PrimeAtlas
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

theorem check_199 : Checks 199 := by
  have eq : rows 199 13 = 132816726 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_211 : Checks 211 := by
  have eq : rows 211 13 = 132694110 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_223 : Checks 223 := by
  have eq : rows 223 13 = 132464100 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_227 : Checks 227 := by
  have eq : rows 227 13 = 132593464 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_229 : Checks 229 := by
  have eq : rows 229 13 = 132854123 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_233 : Checks 233 := by
  have eq : rows 233 13 = 132385921 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_239 : Checks 239 := by
  have eq : rows 239 13 = 132382306 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_241 : Checks 241 := by
  have eq : rows 241 13 = 132324764 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_251 : Checks 251 := by
  have eq : rows 251 13 = 132331624 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_257 : Checks 257 := by
  have eq : rows 257 13 = 132395006 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

end PrimeAtlas
