# A rank bound for local compatibility tests

A real matrix with $n$ columns, at most three nonzero entries per row, at least $k$ in each column and at most one shared position per pair of columns satisfies $kn\le(k+2)\operatorname{rank}(A)$. This is the scalar real specialization of Theorem 1.4 of Dvir, Garg, Oliveira and Solymosi. [Lean rank theorem](SharpDesign.lean) · [Published theorem](https://arxiv.org/abs/1610.08923)

For marked collinear triples on distinct planar lines, let $S$ be the active points and let $K$ be the space of labels that vanish off $S$ and satisfy the interpolation equation on every triple. If each active point occurs at least $k$ times, then $(k+2)\dim K\le2|S|$. In the Erdős 101 compatibility question, it therefore suffices to test each set of at most $\lfloor 2|S|/(k+2)\rfloor$ same-center pair equations. Each test must still meet the full family's interpolation and nonvanishing conditions. The existence of a positive-density family passing these tests remains open. [Planar interpolation](PlanarNullity.lean) · [Local tests](LocalTests.lean) · [Registered geometric target](https://github.com/lefttosolve2/open-math-agents/pull/72894)

The proof replicates incident rows, finds a positive diagonal scaling within a chosen error of balanced column masses, and bounds the sum of squared off-diagonal products in each normalized row by two thirds. An explicit error choice and integrality give the exact rank inequality. [Scaling](NearScaling.lean) · [Row estimate](SharpEnergy.lean) · [Trace estimate](SharpTrace.lean)

[Download the pinned sources and replay instructions](sharp-design-rank.zip). The independent core replay covers 9 Mathlib-only modules. The geometry replay covers 26 modules. [Core audit](verified-core.json) · [Geometry audit](verified-full.json)

Archive SHA-256 is `0373e9de971791c43858c69f9f117ad3e346c4ea6237b674b1d0de51c0355d88`.
