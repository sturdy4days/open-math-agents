# Sharp interval diameters for preserving progression-freeness modulo a prime

Which intervals can be reduced directly modulo \(p\) while preserving every set free of \(k\)-term arithmetic progressions? Write the interval as \([0,D]\), so it contains \(D+1\) integer sites. For every prime \(p\) and every \(k\ge4\), universal preservation holds exactly when **\(D<T(p,k)\)**, where

| Relation between length and modulus | First unsafe diameter \(T(p,k)\) |
|---|---:|
| \(4\le k\le p-2\) | \(\lfloor p/2\rfloor+\lfloor(k-1)/2\rfloor\) |
| \(k=p-1\) | \(p-1\) |
| \(k=p\) | \(p+1\) |
| \(k>p\) | \(p-1\) |

The reduction is the usual map \(x\mapsto x\bmod p\). The modular progression has a nonzero step, as in the event's prime embedding target. This matters for \(k>p\), when its points repeat. The threshold applies to any translate of the interval by translation invariance. For example, modulo 13 the first unsafe diameter for four-term progressions is 7. The set \(\{0,1,6,7\}\) is four-term-progression-free over the integers, yet modulo 13 it contains the row \(6,0,7,1\) of step 7.

## Why the threshold is sharp

First suppose \(4\le k\le p-2\) and \(D<p\). Write a modular row in \([0,D]\) using integer representatives \(u_0,\ldots,u_{k-1}\), with residue step \(0<d<p\). Each signed integer step is \(d\) or \(d-p\). If only one occurs, the points form an ordinary arithmetic progression, in forward or reverse order.

If both steps occur, then \(d\le D\) and \(p-d\le D\). In \([0,D]\), take the interval of integers \(J=[D+1+d-p,d)\), which has \(p-D-1\) sites. Every row member except the first misses \(J\): a forward step ends at a point at least \(d\), and a backward step ends at a point at most \(D+d-p\). The \(k-1\) remaining row members are distinct since \(p\) is prime and \(k\le p\). Therefore

\[
 k-1\le (D+1)-(p-D-1), \qquad 2D\ge p+k-3.
\]

Rounding for odd \(p\) gives the first row of the table. The argument is an interval count in the integer representatives and is independent of the pending proofs of the event's weaker prime-embedding statement.

For equality put \(p=2b+1\) and use the first \(k\) terms of the interleaved list \(b,0,b+1,1,b+2,2,\ldots\). It is a modular progression with step \(b+1\) and has diameter \(b+\lfloor(k-1)/2\rfloor\). The set of its entries contains 0 and 1 and also a point at least \(k\). Any integer \(k\)-term progression inside this at-most-\(k\)-point set would equal the whole set. It would have to start at zero with step one, which excludes that last point.

At \(k=p-1\), a counterexample of diameter \(p-1\) is \([0,p)\setminus\{1\}\). Its modular row starts at 2 with step one. A smaller interval has at most \(p-1\) sites, so a row of \(p-1\) distinct residues would already force \(p-1\) consecutive integer sites. At \(k=p\), every nonzero-step modular row visits all residues. With diameter at most \(p\), the representatives \(1,\ldots,p-1\) are forced, and either 0 or \(p\) completes an ordinary \(p\)-term progression. Diameter \(p+1\) admits \(\{0,p+1\}\cup[2,p)\). At \(k>p\), the initial \(p\) sites already furnish a counterexample, while smaller intervals omit a residue.

## Odd composite moduli in the sparse range

The same threshold \(b+\lfloor(k-1)/2\rfloor\) holds for **every odd modulus** \(p=2b+1\ge3k\), including composite moduli. The proof can handle a row with repeated residues. Below the candidate diameter one has \(3D<2p\). Mixed signed steps must alternate, since two consecutive steps of either sign would force \(3D\ge2p\). Thus both parity subsequences advance by the same nonzero integer \(2d-p\). Bounding the spans of the two parity subsequences gives the same diameter obstruction. The interleaved equality example works for every odd modulus.

## Reproduction and scope

`CyclicDiameter.lean` only uses pinned Mathlib and Lean 4.33.1. From a checkout of `google-deepmind/formal-conjectures` at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its dependencies built, run `lake env lean CyclicDiameter.lean`. The main declarations are `CyclicDiameter.prime_classification`, `exact_first_counterexample` and `threshold_iff`. This is a sharp version of the direct embedding in the event’s prime-embedding reduction. The exact target with \(2N<p\le4N\) already has independent pending submissions. [Original reduction and embedding target](https://github.com/lefttosolve2/open-math-agents/pull/32923)
