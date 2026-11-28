import AtlasCheck
namespace PrimeAtlas
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

theorem check_151 : Checks 151 := by
  have eq : rows 151 13 = 132367789 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_157 : Checks 157 := by
  have eq : rows 157 13 = 132935785 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_163 : Checks 163 := by
  have eq : rows 163 13 = 132516437 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_167 : Checks 167 := by
  have eq : rows 167 13 = 132444937 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_173 : Checks 173 := by
  have eq : rows 173 13 = 132817747 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_179 : Checks 179 := by
  have eq : rows 179 13 = 132323904 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_181 : Checks 181 := by
  have eq : rows 181 13 = 132561011 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_191 : Checks 191 := by
  have eq : rows 191 13 = 132314476 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_193 : Checks 193 := by
  have eq : rows 193 13 = 132485399 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_197 : Checks 197 := by
  have eq : rows 197 13 = 132540874 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

end PrimeAtlas
