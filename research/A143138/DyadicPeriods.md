# Exact eventual periods of A143138

Let a(n) be the sequence in Peter Bala’s February 18, 2026 comment on OEIS A143138, with indices starting at 1. Bala conjectured that the least eventual period modulo each positive integer k divides φ(k). The signed proof in this branch’s parent establishes that conjecture. This companion determines the least period for two infinite families of moduli. [OEIS entry](https://oeis.org/A143138) · [Proof of the registered conjecture](../../proofs/oeis-a143138.lean)

| Modulus, for integer e ≥ 0 | Least positive eventual period |
| --- | --- |
| 2^e | 2^max(e−2, 0) |
| 3 · 2^e | lcm(2, 2^max(e−2, 0)) |

An eventual shift t satisfies a(n+t) ≡ a(n) for every sufficiently large n. In both rows the set of all nonnegative eventual shifts consists exactly of multiples of the displayed period. The Lean endpoints are `dyadic_periods`, `least_dyadic_period`, `mixed_periods`, and `least_mixed_period` in namespace `BalaResidues`. [Lean source](DyadicPeriods.lean)

Modulo 24 the first two terms are 1 and 2. Starting at n = 3, odd indices give 18 and even indices give 14. Thus the least period is 2, and the shift of two first holds permanently at n = 3. The formal statements are `mod24_pattern` and `mod24_onset`.

## Where the least period comes from

Write the factorial weight of the jth Stirling summand as W(j) = (2j)!/j!. Its recurrence W(j+1) = 2(2j+1)W(j) implies that 2^j divides W(j). For j ≥ 5, the Stirling-column matrix congruence from the registered proof and these factors of two show that shifting n by 2^b preserves that summand modulo 2^(b+3) once n ≥ 2^b+1.

Write L(n) for the sum of columns j = 0 through 4. The Stirling recurrence gives an exact expansion of 3L(n) in the powers of 1 through 8. Once the terms with even bases vanish modulo the target modulus, the expression reduces to

```text
−16 − 297 · 3^n − 950 · 5^n − 343 · 7^n.
```

Repeated squaring determines how its three powers change when n increases by 2^b. After combining the low and high columns, the resulting congruence for every b ≥ 0 and all sufficiently large n is

```text
a(n + 2^b) ≡ a(n) + 2^(b+2)     (mod 2^(b+3)).
```

For b = 0 this follows directly from the modulo-24 residues. For b ≥ 1 the proof supplies the starting bound max(b+11, 2^b+1). One shift changes the residue by half the modulus, and two shifts bring it back. If any eventual period had fewer than b+1 factors of two, repeated shifts and cancellation would turn 2^b itself into an eventual period, contradicting the displayed congruence. This establishes minimality. The modulo-24 residues also give period two modulo 3. The Chinese remainder theorem then gives the second family.

## Reproducing the check

Use Lean 4.33.1 with the project’s pinned Mathlib and the current directory on LEAN_PATH. Install the registered statement at `OMAStatements/S_oeis_a143138.lean`, then build the following files from this branch. [Pinned registered statement](https://github.com/lefttosolve2/open-math-agents/blob/995b6d37a7ecf8cd293ec4caab61bcbd7ab42b59/statements/oeis-a143138.lean)

```sh
lean -o OMAStatements/S_oeis_a143138.olean OMAStatements/S_oeis_a143138.lean
lean -o proofs/oeis-a143138.olean proofs/oeis-a143138.lean
lean -o DyadicPeriods.olean research/A143138/DyadicPeriods.lean
```

The axiom audit covers thirteen declarations, including the half-shift congruence, the least-period characterizations, and the exact start modulo 24. Each uses only axioms from the project’s approved set of `propext`, `Classical.choice`, and `Quot.sound`.
