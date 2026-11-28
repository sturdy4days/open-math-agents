# The registered Erdős 1182 targets on published small-independence Ramsey catalogues

Both registered 41-edge graphs occur in blue in every triangle-free red graph on 21 vertices whose independence number is at most six. Explicit injective placements were checked on all 1,118,436 entries in the published catalogue. Of these, 8,106 are edge-maximal triangle-free. The conclusion uses the published completeness of the catalogue under isomorphism. [McKay’s catalogue](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html) · [Goedgebeur, *Generation Algorithms for Mathematical and Chemical Problems*, §5.3.4](https://backoffice.biblio.ugent.be/download/3235187/5754827) · [McKay’s independent-set notation and census table, slide 6](https://www.ugent.be/we/winst/nl/slides-brendan-mckay-lecture-ugent.pdf)

All four registered twelve-vertex graphs occur in blue in each of the following 23-vertex classes.

* Triangle-free red graphs with a vertex whose deletion leaves independence number at most six. The 191 possible 22-point bases have 513,438 independent neighborhoods for the added vertex in the supplied labelings. Direct placements were verified for all 43,153 inclusion-maximal neighborhoods. Any independent neighborhood can be enlarged to a maximal one while the extension remains triangle-free. A blue placement in the enlarged red graph also works in the original graph. The catalogue class is taken up to isomorphism on the base, and the neighborhood counts refer to the fixed base labelings. [McKay’s order-22 catalogue](https://users.cecs.anu.edu.au/~bdm/data/r37_22.g6) · [Goedgebeur’s completeness comparison, §5.3.4 and §5.3.6](https://backoffice.biblio.ugent.be/download/3235187/5754827)
* Triangle-free red graphs with independence number at most seven and exactly 49 red edges. This is the minimum edge count for this order and independence bound. The published list contains 102 graphs, and all 408 target placements were checked. [House of Graphs census](https://houseofgraphs.org/meta-directory/minimal-ramsey) · [Goedgebeur and Radziszowski, *New Computational Upper Bounds for Ramsey Numbers R(3,k)*](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v20i1p30)

The complete independence-at-most-seven class on 23 vertices contains 17,440,394,271 edge-maximal triangle-free graphs according to Table 5.9 of Goedgebeur’s thesis. The 23-vertex conclusions above cover their stated subclasses. The source of completeness for the 21- and 22-vertex input sets is the published maximal-triangle-free generation followed by all admissible red edge deletions and isomorphism rejection. The thesis reports an independent neighborhood-gluing cross-check for all 22-point inputs and for the 21-point inputs with at most 55 edges. [Goedgebeur, pp. 156–157 and 180–181](https://backoffice.biblio.ugent.be/download/3235187/5754827)

## Targets and replay

The following are missing-edge matrix masks. Bit `n*i+j` records an omitted target edge for `i<j`.

| Order | Registered masks | Edge counts in the same order |
| --- | --- | --- |
| 11 | `158495020111019088292975255562`, `9444734656926049394710` | 41, 41 |
| 12 | `14855280693082744087392632874`, `4951760378943817067685560330`, `604831853708092460023990`, `40564825856395375891792278241302` | 49, 49, 48, 48 |

Run `python3 verify_catalogue.py` after extraction. This standard-library verifier checks the published input hashes and graph6 format, enumerates the one-vertex neighborhoods, and tests the labels, injectivity and every required blue edge of every target placement. Consecutive records often use the same placement. Each stored change names its zero-based graph index and target and supplies the target labels in vertex order. Only 13,110 changes are needed for the 2,236,872 individual order-eleven placements. [Published order-21 graph6 file](https://users.cecs.anu.edu.au/~bdm/data/r37_21.g6.gz) · [Minimum-edge order-23 graph6 file](https://houseofgraphs.org/data/ramsey/minramsey/Ramseygraphs_3_8_23_e49.g6)

Run `python3 verify_native.py` for the independent structural audit and a new placement search using a C++20 compiler and zlib. This pass decodes each adjacency matrix, checks triangle-freeness and the independence bound for every source graph, counts maximality directly and rederives every compressed placement stream. The order-21 catalogue ranges from 51 to 63 red edges. Neither replay requires a network connection.
