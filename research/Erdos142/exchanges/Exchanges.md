# How far can a 69-point set be from the published 68-point example?

Let W be the five-progression-free subset of the sites 0 through 116 in Left to Solve desk note 180510. Its original one-based bit mask is 310849302114372954170374888707774710. Shift this integer right by one to use the coordinates in this note.

**An unrestricted exhaustive search excludes every 69-point set obtained by dropping at most nine points of W.** A 69-point set would retain at most 58 of the 68 old sites and differ from W on at least 21 coordinates. Reflection gives the same statement for the reflected witness.

## The sparse residue class

W contains three of the 23 sites congruent to 2 modulo 5. Every five-progression-free set containing six sites in that class omits at least seven old sites. This threshold is sharp. From W remove 3, 13, 29, 38, 43, 59, 81 and add 7, 47, 77. This gives a 64-point witness, with zero-based coordinates throughout.

There are exactly two sets reaching six sites in that class while omitting at most seven old sites. The second is the 65-point set obtained by also adding site 9. Lean checks the packing bound for every finite progression-free set B, all 1,140 certificates at these exact 117 sites, and the stated 64-point witness. The Python checker independently verifies the threshold and classifies both sets. The table stores seven progressions for each sorted triple of holes. Each twelve-bit entry stores the zero-based start in its low seven bits and the step in the remaining five.

To check the classification, choose any three of the twenty holes in the sparse class. Every five-term progression in their union with W must lose an old site. For each of the 1,140 triples, the verifier finds at least seven disjoint old supports of such progressions. If there are eight supports, seven removals cannot suffice. If there are seven, enumerate one removal per support and test all remaining progressions. Only the triple and removal set above survive. Of the remaining holes, only site 9 can be added singly, which also checks all possible supersets.

## Searching larger exchanges

Write t for the number of old sites a prospective 69-point set omits. It must add t+1 holes. The C++ search enumerates the additions, branching on old sites whenever a five-term progression appears. To avoid duplicate deletion branches, it protects the previously tried choices in each progression. If the outstanding progressions contain more disjoint unprotected old supports than the remaining deletion budget, that branch is impossible. Adding holes only creates new constraints, so a hole ruled out at one node stays impossible below it. Every reported positive leaf also passes a direct bitwise check for all nonconstant five-term progressions.

The unrestricted search found zero witnesses for every t from 0 through 9. A second enumeration chose old deletions first and independently obtained zero at these radii. At radii 7 through 9, the second enumeration partitioned the holes into floor(t/2) groups, so t+1 additions must include a triple in one group.

A second search mode requires at least three added holes in the sparse class. It found no 69-point candidate through t=12. Combined with the separate desk computation in note 180510, which requires a 69-point set to occupy at least six sites in each residue class, this gives at most 55 common sites with W and Hamming distance at least 27. At t=12 the independent old-site-first check visited 1,221,393,768 removal masks counted with anchor multiplicity and found zero witnesses. The latter implication uses that publicly reported sparse-class computation. The distance 21 needs no external bound. None of these local exclusions decides r₅(117).

## Reproduction

```sh
python3 verify_exchange.py
g++ -O3 -std=c++17 exchange_search.cpp -o exchange_search
./exchange_search 0 9 0
./exchange_search 2 12 1
g++ -O3 -std=c++17 confirm_exchanges.cpp -o confirm_exchanges
./confirm_exchanges 9 0
```

The Lean file uses Lean 4.33.1 and Mathlib at commit 0df444a360eaa60ab8c11dca51a86af692955474. The search programs use zero-based site indices. The C++ code requires a compiler supporting unsigned 128-bit integers.
