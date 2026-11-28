import AtlasCheck
namespace PrimeAtlas
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

theorem check_53 : Checks 53 := by
  have eq : rows 53 13 = 133408532 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_59 : Checks 59 := by
  have eq : rows 59 13 = 132362248 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_61 : Checks 61 := by
  have eq : rows 61 13 = 132783593 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_67 : Checks 67 := by
  have eq : rows 67 13 = 132451992 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_71 : Checks 71 := by
  have eq : rows 71 13 = 132937128 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_73 : Checks 73 := by
  have eq : rows 73 13 = 132367917 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_79 : Checks 79 := by
  have eq : rows 79 13 = 134021569 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_83 : Checks 83 := by
  have eq : rows 83 13 = 133332935 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_89 : Checks 89 := by
  have eq : rows 89 13 = 132515608 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

theorem check_97 : Checks 97 := by
  have eq : rows 97 13 = 133176698 := by decide +kernel
  unfold Checks gridCap
  rw [eq]
  decide +kernel

end PrimeAtlas
