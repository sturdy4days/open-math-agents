# Rank bounds for real design matrices and an application to Erdős 101

Let a real matrix have $n$ columns, at most three nonzero entries in each row, and at least $k$ in each column. Suppose each pair of distinct columns is simultaneously nonzero in at most one row. Lean proves $kn\le(k+6)\operatorname{rank}(A)$, including $k=0$ and empty index sets. This is the real three-entry case of Corollary 1.4 of Dvir, Saraf and Wigderson. Related work of Dvir, Garg, Oliveira and Solymosi gives a stronger bound for this case. [Formal rank theorem](src/DesignRatio.lean) · [Dvir, Saraf and Wigderson](https://arxiv.org/abs/1211.0330) · [Dvir, Garg, Oliveira and Solymosi, Theorem 1.4](https://arxiv.org/abs/1610.08923)

The proof selects $k$ incident rows per column, scales the resulting matrix with a logarithmic potential, then bounds the off-diagonal sum of squares of its Gram matrix. The trace inequality converts that bound into a rank estimate. A separate argument bounds the nullity directly. [Cover](src/DesignCover.lean) · [Scaling](src/WeakScaling.lean) · [Sparse Gram estimate](src/SparseEnergy.lean) · [Trace inequality](src/GramTrace.lean) · [Nullity bound](src/DesignBound.lean)

## Application to marked triples

On its active vertices, a line-injective family of nondegenerate planar triples has one three-entry interpolation row per triple. If every active vertex lies in at least $k$ triples, the space of compatible interpolating functions supported on the active vertices $S$ has $k\dim K\le6|S|$. The single-file proof below establishes that exact first hypothesis of the signed center-potential proposal. It was checked against that fork commit and the registered upstream ancestors. The second hypothesis asks for a positive-density selection with local compatibility and remains open. [Single-file Lean proof](PlanarInterpolation.lean) · [Verification record](prospective-H1-verification.json) · [Signed parent proposal](https://github.com/sturdy4days/open-math-agents/commit/626f82ae474781a56f088bd3ce5f7d4eb4c1c956) · [Registered geometric target](https://github.com/lefttosolve2/open-math-agents/pull/72894)

## Replay

[Download the eight-module source archive](real-design-rank.zip) and follow its README to replay all 18 public theorems with the pinned Mathlib. Its SHA-256 is `0e011f6908d6fdaca0cdb2956e593400299445c88968702180a5351d769d96dc`. [Kernel output](verification.txt) · [Archive member hashes](real-design-rank.members.sha256)
