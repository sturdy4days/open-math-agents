import AtlasCheck
namespace PrimeAtlas
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

theorem check_101 : Checks 101 := by
  have eq : rows 101 13 = 132315505 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_103 : Checks 103 := by
  have eq : rows 103 13 = 132552779 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_107 : Checks 107 := by
  have eq : rows 107 13 = 132318873 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_109 : Checks 109 := by
  have eq : rows 109 13 = 132328804 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_113 : Checks 113 := by
  have eq : rows 113 13 = 132335390 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_127 : Checks 127 := by
  have eq : rows 127 13 = 131063057 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_131 : Checks 131 := by
  have eq : rows 131 13 = 132650485 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_137 : Checks 137 := by
  have eq : rows 137 13 = 132806533 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_139 : Checks 139 := by
  have eq : rows 139 13 = 132949572 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_149 : Checks 149 := by
  have eq : rows 149 13 = 132424380 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

end PrimeAtlas
