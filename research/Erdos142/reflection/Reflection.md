# Reflection defects for five-term-progression-free subsets of a 117-point interval

Work on the sites 0 through 116. Reflection takes i to 116−i and fixes 58. A defect is a pair whose two sites have different membership. A set with t defects differs from its reflection at 2t sites.

Any 69-point set avoiding all nonconstant five-term arithmetic progressions must have **at least 5 defects if it omits 58** and **at least 16 defects if it contains 58**. The corresponding symmetric-difference bounds against its own reflection are 10 and 32. The unrestricted maximum at length 117 lies between 68 and 69.

## Exact symmetric maxima

| Centre 58 | Maximum number of sites | Attaining mask |
|---|---:|---:|
| Absent | 68 | 155433619512346326993097853606551287 |
| Present | 61 | 160792332159714406194927315347488239 |

Bit i denotes site i. Both attaining sets, including symmetry, cardinality and absence of progressions, were proved in Lean. The 68-point set also gives the lower bound for the registered definition of r₅(117). The ordinary bound r₅(115) = 67 gives r₅(117) ≤ 69 by removing both endpoints. A symmetric set omitting 58 has even cardinality, so its maximum is 68. The interval bounds used here and in the search for centre-absent sets are copied in [r5.txt](r5.txt). [OEIS A003004](https://oeis.org/A003004/b003004.txt)

For the centre-present upper bound, give each positive distance from the centre one variable. For every five-term progression, fold its sites by absolute distance and remove distance zero. At least one of the resulting positive distances must be missing. A 63-point symmetric set would contain 31 full pairs and could omit only 27 distances. The binary proof tree rules this out. Its 69,191 splits cover both states of a distance. Each of its 69,192 leaves exhibits disjoint residual progression supports that require more omissions than remain available. The replay reconstructs the progressions directly from the interval and needs no external extremal values. A larger centred symmetric set would contain a 63-point centred symmetric subset. [Certificate](center-bound.tree.gz) · [Python replay](verify_reflection.py)

## Extending a symmetric core

For a set A, let C consist of the sites whose reflections also belong to A. Removing the t singleton sites leaves this symmetric core of size |A|−t, with the same centre status. Each singleton in A belongs to a different absent pair for which adding one site to C preserves progression-freeness. By symmetry either orientation works individually. Several eligible pairs can obstruct one another when used together.

| Centre-present core size | Full pairs | Number of such cores | Most individually eligible pairs | Defects needed for 69 |
|---:|---:|---:|---:|---:|
| 61 | 30 | 38 | 2 | 8 |
| 59 | 29 | 7,570 | 6 | 10 |
| 57 | 28 | 548,222 | 9 | 12 |
| 55 | 27 | 19,853,832 | 13 | 14 |

The 61-point upper bound and the parity of the centre-present core force t to be even and at least 8. Each row excludes another value. This gives t ≥ 16. The folded enumeration branches on distances. A folded progression with only one undecided distance forces that distance to be missing. Disjoint unresolved supports give a lower bound on how many further distances must be omitted. For a full core, the program counts eligible distances by checking progressions in which a singleton would be the only site at its distance. All the centre-present results in this table use only the five-term progressions of the interval. [Core enumerator](folded_cores.cpp) · [Recorded counts](results.txt)

Searching compatible orientations gives a sharper description of these four core sizes. The largest attainable total sizes are **63, 64, 65 and 65** for centred cores of size 61, 59, 57 and 55, respectively. For example, a 55-point core may admit 13 individually eligible pairs, yet no such core admits more than ten mutually compatible singletons. Each maximum has an attaining mask in the run records. Use `max` in place of `69` in the folded-core command to reproduce them. For odd lengths up to 15 the small-instance test compares these maxima against all ordinary interval subsets. [Run records](results.txt)

For a centre-absent 69-point set, t is odd. The interval search excluded both t = 1 and t = 3. It selects full pairs from the outside inward and tries both orientations of the remaining singletons. If q outer pairs have been processed, b are full, and u = min(t, q−b), then at most u outer singleton sites are possible. A completion requires both inequalities below.

~~~
2b + u + r₅(117−2q) ≥ 69
2(69 − r₅(117−q) − b) ≤ u
~~~

The first removes both outer intervals. For the second, removing either outer interval leaves at most r₅(117−q) sites. Each outer interval must therefore contain at least 69−r₅(117−q) sites. Window pruning uses the same ordinary interval bounds. The count of cores in the search log refers to branches surviving these bounds, so it can differ from the unrestricted enumeration of symmetric cores. [Search](mirror.cpp) · [Recorded counts](results.txt)

## Reproduction

Use a C++17 compiler supporting unsigned 128-bit integers and Python 3.10 or later. Run the following from this directory. The ordinary interval search at t = 3 is the longest of the required runs.

~~~sh
g++ -O3 -std=c++17 mirror.cpp -o mirror
g++ -O3 -std=c++17 folded_cores.cpp -o folded_cores
g++ -O3 -std=c++17 profiles.cpp -o profiles
python3 verify_reflection.py
python3 check_small.py
python3 check_hitting.py
./mirror 117 69 0 3 r5.txt
for pairs in 30 29 28 27; do ./folded_cores 58 1 "$pairs" 69; done
./profiles r5.txt 117 69 0
~~~

The direct small-interval check compares the counts for every size and every defect with exhaustive enumeration through length 19. The second check compares all folded-core eligibility histograms for both centre states at every odd length 3 through 23. The profile program computes both symmetric maxima at every odd length up to 117. Translation embeds an interval of length n in the central n sites of length n+2, and deleting both outer endpoints loses at most one pair. Thus each new maximum is either the previous maximum or that maximum plus two. [Symmetric maxima](symmetric-profiles.tsv)

Lean 4.33.1 checked the general core and singleton bounds, defect parity, the two witnesses and the lower bound for the registered function. The eight audited declarations use only propext, Classical.choice and Quot.sound. The computational upper bounds and enumerations above are reproduced by the accompanying programs. The dependency on the earlier ExchangePacking module is in the parent commit. The pinned Mathlib revision is 0df444a360eaa60ab8c11dca51a86af692955474 and the pinned Formal Conjectures revision is 9097e2f90e66d2f6244209cb1c07f7120d17ec53. [Lean module](MirrorProgressions.lean)
