import AtlasCheck
namespace PrimeAtlas
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

theorem check_383 : Checks 383 := by
  have eq : rows 383 13 = 132500437 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_389 : Checks 389 := by
  have eq : rows 389 13 = 132314155 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_397 : Checks 397 := by
  have eq : rows 397 13 = 132335285 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

end PrimeAtlas
