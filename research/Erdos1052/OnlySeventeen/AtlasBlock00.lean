import AtlasCheck
namespace PrimeAtlas
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

theorem check_11 : Checks 11 := by
  have eq : rows 11 13 = 136987910 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_13 : Checks 13 := by
  have eq : rows 13 13 = 134795080 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_19 : Checks 19 := by
  have eq : rows 19 13 = 139679009 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_23 : Checks 23 := by
  have eq : rows 23 13 = 133179394 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_29 : Checks 29 := by
  have eq : rows 29 13 = 132697599 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_31 : Checks 31 := by
  have eq : rows 31 13 = 128468625 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_37 : Checks 37 := by
  have eq : rows 37 13 = 134388498 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_41 : Checks 41 := by
  have eq : rows 41 13 = 133421417 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_43 : Checks 43 := by
  have eq : rows 43 13 = 132439955 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_47 : Checks 47 := by
  have eq : rows 47 13 = 132547007 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

end PrimeAtlas
