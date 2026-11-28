# An auxiliary prime for Erdős 1052

Fix an odd number `c`. In a balanced completion let `a` be its binary exponent and `S` its finite set of simple odd prime factors. There is a cutoff `N`, depending only on `c`, with the following property. Whenever `a > N`, and five natural numbers have been specified, there is a prime `v` in `S` satisfying all of the following.

- `v` lies above both `c` and the unitary divisor sum of `c`, and `v ≤ N`.
- `v` is congruent to 7 modulo 24 and differs from each of the five specified numbers.
- For every natural number `j`, `v` does not divide `2^j + 1`.
- Exactly one member `z` of `S` satisfies `v ∣ z + 1`, and `z > v`.

The interval theorem for primes congruent to 7 modulo 24 supplies more than five eligible primes. Once an eligible prime is selected, the divisor balance forces its first power to come from a unique larger member of `S`. The formal statement works for an arbitrary odd `c`, including odd numbers with a prime factor of exponent one. [Interval theorem and replay archive](https://github.com/sturdy4days/open-math-agents/blob/06614f115ea62e4ea4d01f8644e3c898b5afddae/research/Erdos1052/ClassSeven/Finiteness.md)

The existing assigned step asks for a uniform upper bound on the smaller of the two named branch primes `p` and `r`. The proposed reduction applies this theorem with the five named values as exclusions. It then asks for a bound with `c` and `v` fixed, first when `v` can be reached from `p` or `r` through descending divisibility steps and second when neither branch reaches `v`. Only finitely many eligible values of `v` need to be considered. These two bounds remain open. [Signed single-file reduction](https://github.com/sturdy4days/open-math-agents/commit/b403d0e55d455048f74ae7d5fbc8ae9b2f904341)

`AnchorForcing.lean` is the proposed first child's complete single-file proof. To replay, stage the signed reduction in the project under its displayed module name and check the proof against that module with the project checker. The two JSON receipts record the exact source hashes, Lean type checks and axioms. The proposed parent must be registered upstream before this becomes an independently submittable child.
