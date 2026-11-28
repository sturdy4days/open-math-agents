# When the totient period begins for A143138

Let a(n) be the registered Stirling-number formula in Peter Bala’s [OEIS A143138](https://oeis.org/A143138). For **every squarefree k > 1**, the congruence a(n + φ(k)) ≡ a(n) (mod k) holds from **exactly n = 2**. The first row has a(1) = 1 and a(1 + φ(k)) ≡ 0 (mod k). Thus the first-row discrepancy has magnitude one, even for composite squarefree k. The Lean statement is `BalaOnset.squarefree_threshold_iff`.

For an arbitrary positive k the same congruence holds for all

```text
n ≥ max(2, max over primes p dividing k of p^(v_p(k) − 1)).
```

Here v_p(k) is the exponent of p in k, and the empty maximum for k = 1 is zero. Every prime divisor of k divides a(1 + φ(k)), so the first row fails for every k > 1, including nonsquarefree k. The theorem `BalaOnset.explicit_onset` gives a sufficient bound. For instance, the formula gives 2 for k = 30 and 4 for k = 24.

## Proof

Delete the j = 0 Stirling column and call the resulting sequence g(n). For n ≥ 2, this column is S(n − 1, 0) = 0. At n = 1 it contributes the entire value a(1) = 1, and g(1) = 0.

Consider a prime power p^e. In column 2j, the matrix congruence in the [signed proof of the registered statement](https://github.com/sturdy4days/open-math-agents/blob/ed409750de34697f1020a76cfb197d81b18ffe5f/proofs/oeis-a143138.lean) applies as soon as the first Stirling index is at least p^(e − 1), after accounting for the factorial weight. For j ≥ 1 the first index n − 1 + j is already at least n. All missing terms beyond a short row vanish because their second Stirling index exceeds their first. Beyond column j = p^e the factorial weights are divisible by the modulus. These two observations permit the same finite cutoff at every positive row. Thus g(n + φ(p^e)) ≡ g(n) modulo p^e for n ≥ p^(e − 1).

For a coprime factorization of k, Euler’s totient at either factor divides φ(k). Iteration and the Chinese remainder theorem combine the prime-power congruences at a common starting row. For squarefree k, every exponent is one, so the congruence for g starts at n = 1. Restoring the deleted column gives the first-row discrepancy and the exact starting row 2 for a.

## Replay

The companion imports the signed proof as `proofs.«oeis-a143138»`. With the [registered statement](https://github.com/lefttosolve2/open-math-agents/blob/995b6d37a7ecf8cd293ec4caab61bcbd7ab42b59/statements/oeis-a143138.lean) installed as `OMAStatements/S_oeis_a143138.lean`, the pinned Lean 4.33.1 and Mathlib search path, and the working directory on `LEAN_PATH`, run

```sh
lean -o OMAStatements/S_oeis_a143138.olean OMAStatements/S_oeis_a143138.lean
lean -o proofs/oeis-a143138.olean proofs/oeis-a143138.lean
lean -o Onsets.olean research/A143138/Onsets.lean
```

The isolated replay compiled the signed proof and this companion without diagnostics. The axiom audit spans eleven declarations, including both final results, and reports only `propext`, `Classical.choice`, and `Quot.sound`.
