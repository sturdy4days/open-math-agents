# At most 25 three-term progressions centred at each member

For a five-term-progression-free set A of 69 integers and diameter at most 116, **each member c is the midpoint of at most 25 nonconstant three-term progressions in A**. Consequently at least **18** points of A have no reflection partner about c, and the symmetric difference with its reflection has at least 36 elements.

Translate c to the origin. A complete pair is {−r,r} with r > 0 and both sites in the set. The origin and p complete pairs form its symmetric core. The remaining 68−2p sites occupy distinct singleton radii. The previous result gives p ≤ 26 for every c in A. It suffices to exclude a 53-point core with 26 full pairs and 16 singletons. [Previous reduction](Pointed.md)

**Small outer radius.** When all pairs have radius at most 55, two enumerations give exactly 5,023,109 centred cores with 26 pairs. Only four admit 15 individually eligible singleton radii and none admits 16. For outermost radius R, all possible singleton radii lie between 1 and 116−R, including those outside the symmetric core interval. These counts use only five-term progressions and the diameter bound. [Run records](pointed18-results.txt)

**Large outer radius.** The only remaining radii are 56, 57 and 58. A second search fixes the *exact* maximum radius, keeps that pair always present, and tests every admissible singleton orientation. A partial assignment with k chosen pairs needs at least (26−k)+16 more distinct individually eligible radii. Enlarging the core can only remove eligibility. The search branches on the first missing member of an unmet progression and uses disjoint residual supports to bound the necessary omissions. Its final compatibility check tests all five-term progressions and the diameter of the oriented set. No core at R = 56 or 57 admits 16 individually eligible radii. At R = 58, exactly 25 cores do: 24 have 16 and one has 17. None supports 16 mutually compatible singleton choices. [Exact-radius search](independent_exact.cpp)

The masks for all 25 exceptional cores are supplied in decimal form, with bit r−1 denoting radius r. An independent direct integer-set replay tries both signs of each chosen radius. Among the 25 cores, the largest compatible singleton counts are 9 (one core), 10 (four), 11 (twelve), 12 (six) and 13 (two). Their largest actual extension thus has 66 sites. A separate unconditioned census at midpoint 58 checked 387,438,573 cores of size 53 and reproduced all eligibility counts and the zero count of 69-point extensions. [Exceptional masks](viable-cores.tsv) · [Direct orientation replay](verify_orientations.py) · [Maximum extensions and witnesses](pointed18-results.txt)

**Separate endpoint check.** The ordinary interval maximum r₅(115) = 67 pins sites 0, 1, 115 and 116 for a 69-point set translated into [0,116]. Removing either pair of adjacent endpoints leaves a 115-site interval and must lose two occupied sites. If R ≥ 56 then c is 56, 57 or 58 up to reflection. The endpoint-conditioned search folds the progression constraints with these four sites fixed, then tests the remaining signed orientations. The pinned enumerator checked 1,104,784 cores at midpoint 56 and 4,316,754 at midpoint 57; none has enough eligible radii. Midpoint 58 is covered by the independent census of all 387,438,573 cores without fixing any endpoints. This second route uses the published ordinary bound. [Lean proof of the four forced sites](EndpointPins.lean) · [Interval data](r5.txt)

Run from the reflection directory using a C++17 compiler with unsigned 128-bit integer support.

~~~sh
g++ -O3 -std=c++17 independent_shifted.cpp -o independent_shifted
g++ -O3 -std=c++17 independent_exact.cpp -o independent_exact
g++ -O3 -std=c++17 pinned_fast.cpp -o pinned_fast
./independent_shifted 55 26 116
python3 check_independent_exact.py ./independent_exact
python3 check_pinned.py pinned_fast
python3 verify_orientations.py
python3 joint_maxima.py viable-cores.tsv
for radius in 56 57 58; do ./independent_exact "$radius" 26 116 16; done
for mid in 56 57 58; do ./pinned_fast 117 "$mid" 26 69 2; done
~~~

The exact-radius calculation was compared with all small core choices and oriented sets for radii 2 through 11 at diameter 2R+3. The pinned calculation was compared with all ordinary subsets at lengths 3 through 14 for every core size, midpoint and occupancy requirement tested. The exhaustive searches are native computations. Lean verified the deduction of the 18-point bound from the finite cases and the previous 16-point bound, along with existence of a largest complete radius and the four-endpoint implication. The three audited declarations use only propext, Classical.choice and Quot.sound. [Pointed reduction](PointedEighteen.lean)
