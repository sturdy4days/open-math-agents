import AtlasCheck
namespace PrimeAtlas
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

theorem check_317 : Checks 317 := by
  have eq : rows 317 13 = 132326464 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_331 : Checks 331 := by
  have eq : rows 331 13 = 132816029 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_337 : Checks 337 := by
  have eq : rows 337 13 = 132562638 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_347 : Checks 347 := by
  have eq : rows 347 13 = 132317149 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_349 : Checks 349 := by
  have eq : rows 349 13 = 132408269 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_353 : Checks 353 := by
  have eq : rows 353 13 = 132361291 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_359 : Checks 359 := by
  have eq : rows 359 13 = 132359473 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_367 : Checks 367 := by
  have eq : rows 367 13 = 132577238 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_373 : Checks 373 := by
  have eq : rows 373 13 = 132318431 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_379 : Checks 379 := by
  have eq : rows 379 13 = 132547293 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

end PrimeAtlas
