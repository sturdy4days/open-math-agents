# Every member of a 69-point set is the midpoint of at most 26 three-term progressions

Let A be a set of 69 integers, of diameter at most 116, with no nonconstant five-term arithmetic progression. Fix **any** c in A. At most 26 positive integers r have both c−r and c+r in A. Equivalently, at least **16 members** of A have their reflection about c outside A. The symmetric difference between A and its reflection therefore has at least 32 elements.

This extends the earlier bound for the prescribed midpoint of a 117-site interval to all 69 choices of a member of A. A separate contribution bounds the number of distinct unordered pairs with a prescribed sum by 31, allowing any sum and no condition on its midpoint. [Prior centred interval result](Reflection.md) · [All-sums result, desk #189454](https://github.com/connoranderson/open-math-agents/blob/af1756fe4f199ffe0d9c54f6885385dfe2358668/research/erdos-142/reflection/CORES-64.md)

## Proof

Translate c to 0. Let p be the number of complete pairs and C their union with the origin. The core has 2p+1 members and the other 68−2p members have distinct positive absolute values. If p ≥ 27, let R be the largest full-pair radius. The diameter bound implies R ≤ 58. The verified symmetric maximum on [−58,58] with the origin present is 61, hence p ≤ 30. [Centred upper-bound replay](verify_reflection.py)

If R ≥ 55, intersect A with [−58,58]. This preserves the entire core. The diameter bound allows exterior points on at most one side, and the pair {−R,R} confines them to the first three sites on that side. The intersection has at least 66 members. But for cores of sizes 55, 57, 59 and 61 the largest compatible extensions inside [−58,58] have sizes 65, 65, 64 and 63, respectively. This excludes all four cases. [Extension counts and witnesses](results.txt)

If R ≤ 54, enumerate symmetric cores supported on radii 1 through 54. Any additional singleton radius r satisfies r ≤ 116−R, since −R and R are present. Individually test the candidate +r against every nonconstant five-term progression. Reflection gives the same answer for −r. The following counts include every core, and the last column is an upper bound on the number of singleton sites even when their mutual compatibility is ignored.

| Full pairs p | Cores with R ≤ 54 | Singleton sites needed | Largest number of eligible radii |
|---:|---:|---:|---:|
| 27 | 37,879 | 14 | 12 |
| 28 | 595 | 12 | 7 |
| 29 | 6 | 10 | 3 |
| 30 | 0 | 8 | — |

Thus p ≤ 26 in both cases. The result uses only the ordinary five-term progressions of the integer interval. No external extremal table is needed.

## Checking the finite cases

The first C++ program branches on whether a radius belongs to the core. It stores sites relative to the current minimum, and checks each possible extension with intersections of shifted bitmasks. The second program partitions by the first missing radius of an unmet progression. It independently finds singleton obstructions by aligning each choice of four occupied positions in a five-term progression. The two enumerations agree on every core count in the table. The Python small-instance check compares the first program with every integer set, modulo translation, and every distinguished member through diameter 15. [Enumeration](shifted.cpp) · [Independent enumeration](independent_shifted.cpp) · [Recorded checks](pointed-results.txt)

~~~sh
g++ -O3 -std=c++17 shifted.cpp -o shifted
g++ -O3 -std=c++17 independent_shifted.cpp -o independent_pointed
python3 check_shifted.py
for p in 27 28 29 30; do ./shifted 54 "$p" 116 69; done
./independent_pointed 54 27 116
~~~

Lean 4.33.1 proves parity of the core, preservation under cropping, the three-site loss bound and the final reduction from the two finite claims to the 16-unmatched-points conclusion. All five audited declarations use only propext, Classical.choice and Quot.sound. The finite claims are verified by the accompanying searches. [Lean reduction](PointedReduction.lean)
