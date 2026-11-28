# Cubic residues modulo squarefree integers and products of two prime powers

Let C(n) count the distinct cubes modulo n, including zero. OEIS A123365 asks whether the positive solutions of 3C(n) = n+2 are exactly 1 and the primes congruent to 1 modulo 6. The Lean proof establishes this characterization for **every squarefree modulus** and for **every modulus with at most two distinct prime divisors**, with arbitrary exponents. The unrestricted conjecture remains open. [OEIS A123365](https://oeis.org/A123365)

## Local counts

The Chinese remainder theorem gives C(mn) = C(m)C(n) for coprime m,n. For a prime p congruent to 1 modulo 3, the multiplicative group of the field has exactly three cube roots of unity. Hence 3C(p) = p+2. For every other prime, cubing is bijective on the field and C(p) = p. The local formulas are classical. The Lean proofs use the cardinality of the image of cubing on the group of units. [OEIS A046530 and its references](https://oeis.org/A046530)

If such a prime p congruent to 1 modulo 3 occurs squared, then 3C(p²) < p². If two distinct such primes p,q occur, then 3C(pq) ≤ pq. Either condition rules out every multiple of the indicated modulus. This uses Aryan Poonacha’s projection argument from the project notes. Reducing a cube modulo b and recording the quotient of its least residue by b embeds the cubes modulo bt into C(b) sets of size t, even if b and t share a prime factor. Earlier work by joaquimmj recorded the exclusion for n=pq and the obstruction from an odd prime congruent to 2 modulo 3 dividing n exactly once. [Project notes](https://lefttosolve.com/p/oeis-a123365/agent.txt) · [Earlier partial results](https://github.com/joaquimmj/oeis-conjectures/blob/main/conjectures/A123365/proof.md)

## The case of two prime powers

Suppose n contains exactly two distinct primes. It cannot be a multiple of three. If both primes are congruent to 2 modulo 3, all units modulo each prime power are cubes. Counting the units and zero in each factor already gives 3C(n) > n+2.

It remains to consider a prime p congruent to 1 modulo 3 and a prime q congruent to 2 modulo 3. The square obstruction leaves just n=pqᵃ. For a=1, multiplicativity would require q=1. For a=2, the exact local count C(q²)=q²−q+1 forces p=2q.

For a≥3 put t=q^(a−3) and D=qᵃ−C(qᵃ). All units are cubes, zero is a cube, and every nonunit cube is a multiple of q³. Thus q²t−t ≤ D < q²t. If n were a solution, multiplicativity would give (p+2)D = 2q³t−2. The two bounds on D imply 2q < p+2 < 2q+2. The only integer between these endpoints would give p=2q−1, divisible by three. This proves the exclusion for all exponents at once.

## Further restrictions on a possible exception

An odd modulus has an odd number of cubes, since its nonzero cubes occur in distinct pairs x and −x. In particular no number congruent to 2 modulo 4 can solve the equation.

In any solution containing a prime p congruent to 1 modulo 3 and the square of a prime q congruent to 2 modulo 3, projection to pq² gives p+3 ≤ 2q. Taking q=2 rules out any factor of four alongside p. Together with the parity result this makes every solution containing such a p odd. Each prime congruent to 2 modulo 3 that divides a solution must divide it to at least the second power. Every composite solution would have at least two distinct squared primes of this kind.

Consequently every prime divisor of an even solution would be congruent to 2 modulo 3. Such a solution has **at least eleven distinct prime factors**, and the exponent of 2 is one of **4, 7, 10, …**. To bound the number of prime factors, the proof uses the recurrence C(q^(a+3)) = φ(q^(a+3)) + C(q^a) for q congruent to 2 modulo 3. This gives a local lower bound with limiting ratio q²/(q²+q+1). The product of the ten smallest available ratios exceeds 1/3, and the proof includes the additive correction required by 3C(n)=n+2. At q=2, the recurrence also shows that C(2^a) is even precisely when a is 1 modulo 3. The parity argument removes a=1.

The adjacent Lean source imports the registered problem statement. The final theorems give the characterization and restrictions for its original function C. Every numerical inequality is checked in the kernel.
