# Matchings in every subset of a remaining Erdős 1182 host

Let G be a triangle-free red graph on 23 vertices whose blue complement avoids one of the four registered twelve-vertex targets. Every fifteen-vertex subset contains six disjoint red edges. In particular G contains ten disjoint red edges. These restrictions hold separately for each target.

| Size of subset | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Red matching size at least | 1 | 2 | 3 | 4 | 5 | 6 | 6 | 7 | 7 | 8 | 8 | 9 | 9 | 10 |

The previous ten-set theorem gives red independence number at most nine. The four target masks are 14855280693082744087392632874, 4951760378943817067685560330, 604831853708092460023990 and 40564825856395375891792278241302. [Ten-set theorem](https://github.com/sturdy4days/open-math-agents/blob/42fdc972988ec671af29817ce9d20569d5d9e709/research/Erdos1182/all-ten-set-cutoffs/AllTenSetCutoffs.md)

## A five-cycle with seven isolates

Suppose G has twelve vertices inducing a red subgraph of a five-cycle with seven isolates. If a cycle edge is missing, the remaining cycle vertices form a subgraph of a five-vertex path. Its three alternating vertices and the seven isolates are independent, which gives all four targets. Otherwise the red edges on this set form the full five-cycle. Of the eleven vertices outside it, some two are joined in red, since an independent eleven-set contains an independent ten-set.

Fix the two ends of this red edge. Each of the twelve original vertices has at most one red neighbor among those ends. Two adjacent cycle vertices cannot touch the same end. Enlarge the contact assignments on the cycle to maximal ones under these restrictions. Each isolate can be assigned to one end. Permuting the seven isolates sorts their choices. There are 80 profiles on the resulting fourteen vertices. The checker reconstructs each profile and verifies twelve-vertex blue placements for each of the four targets. Thus the five-cycle with seven isolates is impossible anywhere in G.

## Fifteen vertices and the Tutte–Berge formula

Suppose a fifteen-vertex induced subgraph Y has maximum matching size at most five. By the Tutte–Berge formula there is a set S such that the number of odd-order connected components of Y−S exceeds |S| by at least five. There can be at most nine components altogether, since one vertex from each component forms an independent set in G. Therefore |S|≤4.

For each s from zero through four, partition 15−s into at most nine component sizes with at least s+5 odd parts. There are 97 cases. For each case the certificate specifies how many vertices to retain from each component. Red edges cannot run between different components. Complete the induced graph on the retained vertices of each component to a maximal triangle-free graph on those same vertices. Blue target placements, independent sets and blue copies of the complete graph with a five-cycle removed transfer from these enlarged red graphs to the original coloring.

The retained sizes give 43 distinct tuples and need component catalogues only up to order eleven. The verifier checks every choice of maximal component representatives, permuting equal-sized components to order their catalogue indices. Among the 173 resulting tuples, 91 have an explicit independent ten-set, 81 have explicit blue injections of all four targets and one has the five-cycle configuration proved above. Every one of the 97 component cases contradicts the assumed counterexample, proving the six-edge bound on fifteen vertices. [Verified maximal component catalogues](https://github.com/sturdy4days/open-math-agents/blob/6ddca655b26e77f332e8b763b1b73492503e0ac8/research/Erdos1182/small-image-hosts/SmallImageHosts.md)

For a subset of size m≤15, extend to fifteen vertices and remove the extra vertices from its six-edge matching. At least m−9 edges survive. A sixteen-set contains a fifteen-set. In every set of size at least seventeen there is a red edge, since the red independence number is at most nine. Remove the two ends, apply the bound inductively and restore that edge. This gives six plus the integer part of (m−15)/2 for every m≥15.

## Reproduction

Extract the source archive and run `python3 verify.py`. The checker verifies every embedding, independently generates the component partitions and checks each catalogue product. It checks the SHA-256 of the embedded, previously replayed order-eleven catalogue archive before reading its representatives. The mathematical argument uses the standard Tutte–Berge matching formula. The finite tables use the Python standard library.
