import AtlasBlock00
import AtlasBlock01
import AtlasBlock02
import AtlasBlock03
import AtlasBlock04
import AtlasBlock05
import AtlasBlock06
import AtlasBlock07

namespace PrimeAtlas

private def keys : List ℕ := [11,13,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397]
private theorem all_keys : ∀q∈keys, Checks q := by
  intro q h
  simp only [keys,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_11
  · exact check_13
  · exact check_19
  · exact check_23
  · exact check_29
  · exact check_31
  · exact check_37
  · exact check_41
  · exact check_43
  · exact check_47
  · exact check_53
  · exact check_59
  · exact check_61
  · exact check_67
  · exact check_71
  · exact check_73
  · exact check_79
  · exact check_83
  · exact check_89
  · exact check_97
  · exact check_101
  · exact check_103
  · exact check_107
  · exact check_109
  · exact check_113
  · exact check_127
  · exact check_131
  · exact check_137
  · exact check_139
  · exact check_149
  · exact check_151
  · exact check_157
  · exact check_163
  · exact check_167
  · exact check_173
  · exact check_179
  · exact check_181
  · exact check_191
  · exact check_193
  · exact check_197
  · exact check_199
  · exact check_211
  · exact check_223
  · exact check_227
  · exact check_229
  · exact check_233
  · exact check_239
  · exact check_241
  · exact check_251
  · exact check_257
  · exact check_263
  · exact check_269
  · exact check_271
  · exact check_277
  · exact check_281
  · exact check_283
  · exact check_293
  · exact check_307
  · exact check_311
  · exact check_313
  · exact check_317
  · exact check_331
  · exact check_337
  · exact check_347
  · exact check_349
  · exact check_353
  · exact check_359
  · exact check_367
  · exact check_373
  · exact check_379
  · exact check_383
  · exact check_389
  · exact check_397

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem checks_of_prime {q : ℕ} (pr : q.Prime) (lo : 11≤q) (hi : q≤397) (ne : q≠17) : Checks q := by
  have cover : ∀t : Fin 398, t.val.Prime → 11≤t.val → t.val≠17 → t.val∈keys := by decide +kernel
  exact all_keys q (cover ⟨q,by omega⟩ pr lo ne)
end PrimeAtlas
