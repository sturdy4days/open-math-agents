# Three-pencil reduction and its finite sampling proof

The signed reduction retains a linear subset of points with disjoint seven-point pencil neighborhoods and splits curve extraction into finite sampling and a geometric density estimate. The source is in `Reduction.lean`. The parent is the Melchior three-pencil step. [Registered parent](https://github.com/lefttosolve2/open-math-agents/pull/59532) · [Signed one-file reduction](https://github.com/sturdy4days/open-math-agents/commit/5ed9b71ff384d062b322d213dc43d70a506d62f2)

`Proof.lean` proves the proposed first step in one file. It uses the signed reduction as its only direct import. The degree-dependent sample size equals the dimension of the bivariate polynomial space. The proof was checked locally against the full reduction, including all five registered ancestor reductions. The second step asks for a positive density of singular samples and remains open.

`verified.json` records the exact first-step target and proof digest. `reduction-axioms.json` records the axiom checks for nine declarations in the parent. The six standalone algebra modules and their replay script are in the directory above.
