# The first repeating row of A143138

For every positive exponent e, the least eventual period of A143138 modulo 2^e starts at **exactly row max(2,e)**. The same starting row holds modulo 3·2^e for every e ≥ 0. In both families, this is true for every positive eventual period, and **each individual positive row before the starting row fails the congruence**. The sequence uses the OEIS indexing, with a(1) = 1 and a(2) = 2. [OEIS A143138](https://oeis.org/A143138) · [Lean proof](DyadicTransient.lean)

| Modulus | Least period | First permanently repeating row |
| --- | ---: | ---: |
| 4 | 1 | 2 |
| 8 | 2 | 3 |
| 16 | 4 | 4 |
| 24 | 2 | 3 |
| 32 | 8 | 5 |
| 96 | 8 | 5 |

In the dyadic family the least period is 2^max(e−2,0). In the mixed family it is lcm(2, 2^max(e−2,0)). Those period lengths are proved in the companion imported here. Peter Bala’s conjecture in the OEIS entry concerns an eventual period dividing Euler’s totient. The merged statement pull request by Denyven also describes a proof of that general bound. [Exact period lengths](DyadicPeriods.md) · [Denyven’s statement and proof outline](https://github.com/lefttosolve2/open-math-agents/pull/14894)

## Why every early row fails

For n ≥ 2 the first two weighted Stirling columns contribute exactly 2^n−2. After removing 2^n from a(n), the other columns admit a common return from as early as n = e−1 modulo 2^e, provided n ≥ 2.

To see this, expand k! times the kth Stirling number of the second kind as an alternating sum of powers of integer bases with binomial coefficients. At k = 2j the overall sign is positive. For j ≥ 2 and an even base i, the numerator of the jth weighted column is divisible by 2^(n+1+v₂(j!)). The factor 2^v₂(j!) accounts for the denominator j!. For an odd base, Euler’s theorem supplies arbitrarily large common return shifts even before canceling the factorial. Columns with j ≥ e vanish by divisibility of their weights by 2^j. Together these statements give the required returns for a(n)−2^n.

Let t be a positive eventual period. Compare rows n and n+t after shifting both forward by the same large return. In the stable tail, the original sequence repeats with period t and the powers of two have vanished. This brings the congruence for the adjusted sequence back to rows n and n+t. If n ≥ max(2,e), the adjustment is already zero there, so the original sequence repeats too.

If 2 ≤ n < e, apply the same argument modulo 2^(n+1). The subtracted term 2^n is nonzero in row n, and 2^(n+t) is zero in row n+t. Therefore the two original residues differ already at this smaller modulus. Row 1 fails separately by parity. The alternating residues modulo 3 from row 2 give the mixed-modulus result by the Chinese remainder theorem, including the case e = 0.

## Formal endpoints and replay

In namespace `BalaTransient`, `shift_at_iff` and `mixed_shift_at_iff` state the equivalence separately for each positive index n and each positive eventual period. The endpoints `least_shift_onset` and `least_mixed_shift_onset` state the exact starting rows for the least periods.

Follow the companion’s instructions to build the registered statement and its general proof with Lean 4.33.1 and the project-pinned Mathlib, then build both research modules from the repository root with the current directory on LEAN_PATH. [Prerequisites](DyadicPeriods.md)

```sh
lean -o research/A143138/DyadicPeriods.olean research/A143138/DyadicPeriods.lean
lean -o research/A143138/DyadicTransient.olean research/A143138/DyadicTransient.lean
```

The axiom audit covers twelve declarations including the spectral expansion, the common return theorem, and all six statements about the starting row.
