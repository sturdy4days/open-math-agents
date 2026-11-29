# From fixed autocorrelation windows to growing cross-correlation averages

For real sequences with absolute value at most one, define

```text
C_fg(N,h) = Σ_{n=1}^N f(n) g(n+h)
A_fg(N,H) = (1/(NH)) Σ_{h=1}^H |C_fg(N,h)|.
```

Suppose that for every δ > 0 there is a fixed positive integer K with 1/K < δ such that A_ff(N,K) < δ for all sufficiently large N. Then for every sequence of partners g_N bounded by one and every integer window H(N) tending to infinity,

```text
A_{f,g_N}(N,H(N)) → 0.
```

This is `CorrelationTransfer.cross_uniform`. The partner may vary with N, and H(N) may grow faster than N. Taking g_N(x) = g(b(N)+x) allows the initial shift b(N) to vary arbitrarily. The assumption involves f alone. The corollary `cross_uniform_of_fixed_shifts` proves the same limit when C_ff(N,h)/N tends to zero for every fixed positive h. The connection is a finite sum of limits for each fixed K, proved in `fixed_window_of_fixed_shifts`.

## Finite bound and proof

For any 1 ≤ K ≤ min(H,N), the bound proved by `CorrelationTransfer.finite_cross` is

```text
A_fg(N,H)² ≤ 8 (1/K + 2 A_ff(N,K) + 2 K/N).
```

Take a block of K consecutive shifts beginning at b. Translate the length-N truncation of f by i for 0 ≤ i < K inside 2N coordinates. Use the test vector formed from g(b+1), …, g(b+2N). This puts b entirely in the test vector, whose squared norm is at most 2N for every b. For lag d < K, the inner product of two translated vectors differs from the full autocorrelation C_ff(N,d) by at most d. The diagonal is at most N. Each off-diagonal lag occurs at most twice per row, so each absolute row sum is bounded by

```text
R = N + 2 Σ_{h=1}^K |C_ff(N,h)| + 2 K².
```

Choose a sign for each vector to turn the sum of absolute cross-correlations into a single inner product. The row bound gives squared norm at most KR for the signed sum, and Cauchy–Schwarz bounds the squared block total by 2NKR. Cover the H shifts using ⌊H/K⌋ consecutive full blocks and the final full block ending at H. Nonnegativity permits the overlap. The number of blocks is at most 2H/K, which gives the constant 8 after squaring and normalizing.

For the limit, given ε > 0, use δ = ε²/41 to select K. Eventually N ≥ K, H(N) ≥ K, K/N < δ and A_ff(N,K) < δ. The finite bound is then less than 40δ < ε². Only one fixed K is used at each tolerance.

## Source guide

| Files under `src/` | Contents |
| --- | --- |
| SignedGram, BlockCover | Signed Gram estimates, Cauchy–Schwarz and the cover of a partial final block |
| TruncatedTranslation, GramRows, FourierBlock | Finite translated vectors, their row bounds and the estimate for any starting shift |
| CrossAverage, CrossTransfer | Inclusive averages, the finite bound and the growing-window limit |
| CrossWindows | The limit argument with separate cross-correlation and autocorrelation functions |
| GrowingWindows, SparseGood, FixedShift | Iterated fixed windows and the positive fixed-shift corollary |

The analytical antecedents for Liouville sequences are external mathematical inputs. For example, Matomäki, Radziwiłł and Tao, *An averaged form of Chowla's conjecture*, Theorem 1.1, gives a quantitative averaged estimate in the range 10 ≤ H ≤ N that supplies the fixed-window hypothesis. All Lean proofs in this packet concern the deterministic transfer and its stated corollaries. [Corrected preprint](https://arxiv.org/abs/1503.05121v3)

## Reproduce the kernel checks

The packet uses Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. With Git, Python 3 and Elan available, run these commands from the extracted packet directory.

```sh
sha256sum --check SHA256SUMS
elan toolchain install leanprover/lean4:v4.33.1
git clone https://github.com/leanprover-community/mathlib4.git mathlib4
git -C mathlib4 checkout 0df444a360eaa60ab8c11dca51a86af692955474
(cd mathlib4 && lake exe cache get)
python3 replay.py mathlib4
```

The replay checks the Lean version, the Mathlib commit and every dependency revision in Mathlib's manifest. It builds all packet sources afresh in a temporary directory with warnings treated as errors. A final Lean run prints the axioms of each public theorem and checks them against `propext`, `Classical.choice` and `Quot.sound`. The original replay output appears in `verification.txt`. An existing Mathlib checkout with a shared package cache can be passed directly, with `--packages-dir`, `--build-lib` or `--lean` as needed.
