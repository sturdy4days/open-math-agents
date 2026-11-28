import AtlasCheck
namespace PrimeAtlas
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

theorem check_263 : Checks 263 := by
  have eq : rows 263 13 = 132583315 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_269 : Checks 269 := by
  have eq : rows 269 13 = 132316753 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_271 : Checks 271 := by
  have eq : rows 271 13 = 132627047 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_277 : Checks 277 := by
  have eq : rows 277 13 = 132344499 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_281 : Checks 281 := by
  have eq : rows 281 13 = 132548869 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_283 : Checks 283 := by
  have eq : rows 283 13 = 132313347 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_293 : Checks 293 := by
  have eq : rows 293 13 = 132545368 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_307 : Checks 307 := by
  have eq : rows 307 13 = 132602496 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_311 : Checks 311 := by
  have eq : rows 311 13 = 132314611 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_313 : Checks 313 := by
  have eq : rows 313 13 = 132425764 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

end PrimeAtlas
