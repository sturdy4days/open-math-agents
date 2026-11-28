import OddChaseBlock00
import OddChaseBlock01
import OddChaseBlock02
import OddChaseBlock03
import OddChaseBlock04
import OddChaseBlock05
import OddChaseBlock06

/-! All 169 prime-divisor exclusions in the exponent-11 case. -/

namespace OddExponent
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 5000

def primeBlock0 : List ℕ := [1009, 1013, 1039, 1049, 1097, 1103, 1151, 1153, 1181, 1193, 1229, 1237, 1277, 1279, 1283, 1289, 1307, 1327, 1361, 1399, 1427, 1439, 1451, 1481, 1487]

private theorem cover0 {n t : ℕ} (H : ChaseCase n) (ht : t ∈ primeBlock0) : ¬ t ∣ padicValNat 2 n := by
  simp only [primeBlock0, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case1009 H
  · exact case1013 H
  · exact case1039 H
  · exact case1049 H
  · exact case1097 H
  · exact case1103 H
  · exact case1151 H
  · exact case1153 H
  · exact case1181 H
  · exact case1193 H
  · exact case1229 H
  · exact case1237 H
  · exact case1277 H
  · exact case1279 H
  · exact case1283 H
  · exact case1289 H
  · exact case1307 H
  · exact case1327 H
  · exact case1361 H
  · exact case1399 H
  · exact case1427 H
  · exact case1439 H
  · exact case1451 H
  · exact case1481 H
  · exact case1487 H

def primeBlock1 : List ℕ := [1499, 1511, 1523, 1559, 1567, 1571, 1579, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1721, 1733, 1789, 1823, 1871, 1889, 1933, 1973, 1987, 2017, 2027]

private theorem cover1 {n t : ℕ} (H : ChaseCase n) (ht : t ∈ primeBlock1) : ¬ t ∣ padicValNat 2 n := by
  simp only [primeBlock1, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case1499 H
  · exact case1511 H
  · exact case1523 H
  · exact case1559 H
  · exact case1567 H
  · exact case1571 H
  · exact case1579 H
  · exact case1609 H
  · exact case1613 H
  · exact case1621 H
  · exact case1627 H
  · exact case1667 H
  · exact case1669 H
  · exact case1699 H
  · exact case1721 H
  · exact case1733 H
  · exact case1789 H
  · exact case1823 H
  · exact case1871 H
  · exact case1889 H
  · exact case1933 H
  · exact case1973 H
  · exact case1987 H
  · exact case2017 H
  · exact case2027 H

def primeBlock2 : List ℕ := [2029, 2081, 2129, 2141, 2153, 2203, 2221, 2237, 2239, 2243, 2333, 2339, 2341, 2347, 2381, 2383, 2393, 2399, 2441, 2447, 2477, 2543, 2549, 2609, 2647]

private theorem cover2 {n t : ℕ} (H : ChaseCase n) (ht : t ∈ primeBlock2) : ¬ t ∣ padicValNat 2 n := by
  simp only [primeBlock2, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case2029 H
  · exact case2081 H
  · exact case2129 H
  · exact case2141 H
  · exact case2153 H
  · exact case2203 H
  · exact case2221 H
  · exact case2237 H
  · exact case2239 H
  · exact case2243 H
  · exact case2333 H
  · exact case2339 H
  · exact case2341 H
  · exact case2347 H
  · exact case2381 H
  · exact case2383 H
  · exact case2393 H
  · exact case2399 H
  · exact case2441 H
  · exact case2447 H
  · exact case2477 H
  · exact case2543 H
  · exact case2549 H
  · exact case2609 H
  · exact case2647 H

def primeBlock3 : List ℕ := [2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2819, 2837, 2851, 2903, 2927, 2939, 3037, 3061, 3089, 3121, 3169, 3191, 3203, 3209, 3221, 3253, 3307]

private theorem cover3 {n t : ℕ} (H : ChaseCase n) (ht : t ∈ primeBlock3) : ¬ t ∣ padicValNat 2 n := by
  simp only [primeBlock3, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case2689 H
  · exact case2693 H
  · exact case2699 H
  · exact case2707 H
  · exact case2711 H
  · exact case2719 H
  · exact case2741 H
  · exact case2753 H
  · exact case2819 H
  · exact case2837 H
  · exact case2851 H
  · exact case2903 H
  · exact case2927 H
  · exact case2939 H
  · exact case3037 H
  · exact case3061 H
  · exact case3089 H
  · exact case3121 H
  · exact case3169 H
  · exact case3191 H
  · exact case3203 H
  · exact case3209 H
  · exact case3221 H
  · exact case3253 H
  · exact case3307 H

def primeBlock4 : List ℕ := [3323, 3361, 3371, 3373, 3389, 3449, 3457, 3491, 3511, 3533, 3547, 3583, 3593, 3631, 3671, 3673, 3691, 3709, 3727, 3761, 3769, 3821, 3881, 3917, 3923]

private theorem cover4 {n t : ℕ} (H : ChaseCase n) (ht : t ∈ primeBlock4) : ¬ t ∣ padicValNat 2 n := by
  simp only [primeBlock4, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case3323 H
  · exact case3361 H
  · exact case3371 H
  · exact case3373 H
  · exact case3389 H
  · exact case3449 H
  · exact case3457 H
  · exact case3491 H
  · exact case3511 H
  · exact case3533 H
  · exact case3547 H
  · exact case3583 H
  · exact case3593 H
  · exact case3631 H
  · exact case3671 H
  · exact case3673 H
  · exact case3691 H
  · exact case3709 H
  · exact case3727 H
  · exact case3761 H
  · exact case3769 H
  · exact case3821 H
  · exact case3881 H
  · exact case3917 H
  · exact case3923 H

def primeBlock5 : List ℕ := [3929, 3947, 3989, 4001, 4019, 4027, 4049, 4051, 4073, 4099, 4111, 4201, 4229, 4271, 4273, 4327, 4349, 4357, 4391, 4409, 4441, 4451, 4463, 4481, 4483]

private theorem cover5 {n t : ℕ} (H : ChaseCase n) (ht : t ∈ primeBlock5) : ¬ t ∣ padicValNat 2 n := by
  simp only [primeBlock5, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case3929 H
  · exact case3947 H
  · exact case3989 H
  · exact case4001 H
  · exact case4019 H
  · exact case4027 H
  · exact case4049 H
  · exact case4051 H
  · exact case4073 H
  · exact case4099 H
  · exact case4111 H
  · exact case4201 H
  · exact case4229 H
  · exact case4271 H
  · exact case4273 H
  · exact case4327 H
  · exact case4349 H
  · exact case4357 H
  · exact case4391 H
  · exact case4409 H
  · exact case4441 H
  · exact case4451 H
  · exact case4463 H
  · exact case4481 H
  · exact case4483 H

def primeBlock6 : List ℕ := [4513, 4639, 4643, 4657, 4663, 4673, 4679, 4703, 4723, 4729, 4793, 4801, 4813, 4817, 4877, 4889, 4919, 4933, 4957]

private theorem cover6 {n t : ℕ} (H : ChaseCase n) (ht : t ∈ primeBlock6) : ¬ t ∣ padicValNat 2 n := by
  simp only [primeBlock6, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case4513 H
  · exact case4639 H
  · exact case4643 H
  · exact case4657 H
  · exact case4663 H
  · exact case4673 H
  · exact case4679 H
  · exact case4703 H
  · exact case4723 H
  · exact case4729 H
  · exact case4793 H
  · exact case4801 H
  · exact case4813 H
  · exact case4817 H
  · exact case4877 H
  · exact case4889 H
  · exact case4919 H
  · exact case4933 H
  · exact case4957 H

def excludedElevenPrimes : List ℕ := primeBlock0 ++ primeBlock1 ++ primeBlock2 ++ primeBlock3 ++ primeBlock4 ++ primeBlock5 ++ primeBlock6

theorem excludes_169 {n t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % 2 = 1) (he : n.factorization 3 = 11)
    (ht : t ∈ excludedElevenPrimes) : ¬ t ∣ padicValNat 2 n := by
  have H : ChaseCase n := ⟨hn,hs,ha,he⟩
  simp only [excludedElevenPrimes, List.mem_append, or_assoc] at ht
  rcases ht with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · exact cover0 H h0
  · exact cover1 H h1
  · exact cover2 H h2
  · exact cover3 H h3
  · exact cover4 H h4
  · exact cover5 H h5
  · exact cover6 H h6

#print axioms excludes_169
end OddExponent
