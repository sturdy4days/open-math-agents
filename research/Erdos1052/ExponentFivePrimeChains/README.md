# Counting shifted prime factors in the exponent-five case of Erdős 1052

Let $n$ be unitary perfect, with $3$ its only repeated odd prime and $v_3(n)=5$. Put $a=v_2(n)$. Count each prime $p\ne3$ dividing $n$ for which $4\mid p+1$ and $p+1$ has an odd prime factor. Call this count $C$. The registered question asks for an absolute upper bound on $C$ under additional restrictions on $a$. That uniform bound remains open. [Registered leaf](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R3.H1) · [Parent reduction by physbuzz](https://github.com/lefttosolve2/open-math-agents/pull/40868)

## Two endpoint counts suffice

Join counted primes $p$ and $q$ when $p+1=8q$. Such a chain has at most five consecutive links. Modulo 7, the step $q\mapsto8q-1$ subtracts one each time. Seven consecutive vertices would include a multiple of 7. The only possible prime at that position is 7, whose putative neighbors would be 1 and 55.

It suffices to bound two sets. The first consists of counted $p$ for which $p+1$ is not eight times a prime. The second consists of counted $p=8q-1$ where $q$ is prime and $q\equiv1\pmod{12}$. A Mersenne prime $q=2^w-1>3$ cannot be the endpoint of such a link. Here $w$ is odd, so $p=2^{w+3}-9$ factors as a difference of squares. The one remaining exception is $q=3$, giving $p=23$.

If the two counts have uniform bounds $A$ and $B$, respectively, then $C\le6(A+B+1)$. The single-file reduction passed the official linter and the pinned Lean kernel against the exact parent. Both endpoint bounds remain open. [Signed reduction](https://github.com/sturdy4days/open-math-agents/commit/dbfc45ed7c3a4751cff89a642acd1df8263f254e)

## An unconditional estimate

Write $t=v_3(2^a+1)$. Without any of the additional sieves on $a$, two verified inequalities give
$$
  3C+2t\le a+3,\qquad 16C+34t\le 5a+151.
$$
These let one bound $C$ for a specified exponent $a$. The second inequality uses the forced chain $3^5+1=4\cdot61$, $61+1=2\cdot31$, $31+1=32$, together with a count of the prime links above. [First estimate](CountLedger.lean) · [Second estimate](ActualCompression.lean)

A separate estimate uses two counts of simple odd prime divisors of $n$. Let $H$ count those already counted in $C$ with $32\mid p+1$, and let $M$ count those of the form $2^w-1$, excluding 3. Then
$$
 C+28t\le 7H+14M+154.
$$
Thus bounds on the number of these two kinds of primes suffice even if other primes of the form $2q-1$ occur in long chains. [Counting proof](MixedCount.lean)

There is also a bound using just three residue classes. Among prime divisors of $n$, let $N_1,N_2,N_3$ count primes congruent to $31\bmod480$, $127\bmod1920$, and $1663\bmod1920$, respectively. Then
$$
 C+36t\le 19N_1+18N_2+3N_3+207.
$$
All three classes lie in $31\bmod96$. If $N$ is the total number of prime divisors in that one class, the resulting estimate is $C+36t\le19N+207$. A uniform bound on $N$ would therefore settle this leaf. [Three-class bound](ActualResidues.lean) · [One-class bound](ActualDepth.lean)

## Which exponents survive the sieve?

The factor $61$ already comes from $3^5+1$. If another simple support prime $q$ also has $61\mid q+1$, the unitary divisor product would contain two factors of 61, contradicting its permitted multiplicity.

In every congruence class containing a candidate exponent $b\equiv2\pmod4$ that passes the registered sieve, there are arbitrarily large exponents that pass the same sieve and nevertheless force that collision. On the odd side, every $a=4269r^k$ with $r>257$ prime and $r\equiv1\pmod3$ passes the sieve. The prime $8539$ divides $2^a+1$ and $8539+1=4\cdot5\cdot7\cdot61$. This excludes the entire family. Earlier work on the fixed 61 channel is credited in the packet. [Even exponents](DenseRough.lean) · [Odd exponents](OddCountedPrime.lean)

## Prime chains and local tests

For a fixed multiplier $A\ge 2$, start at $x$ and iterate $x\mapsto Ax-1$. For every prime to have some initial residue that keeps all $r$ terms nonzero modulo that prime, it is necessary and sufficient that every prime divisor of $A-1$ exceed $r$. The residue may depend on the prime. Choosing $A=2^e$ with $e$ a sufficiently large prime gives such examples for any length. One can also restrict the starts so that all vertices are $7\bmod24$ and the vertices and their successors avoid prescribed small odd prime factors. Any one selected vertex can take arbitrarily large prime values in the resulting class. [Exact criterion](AffineSieve.lean) · [Progression and primality theorem](FinitePrimeProfiles.lean)

There is an explicit chain of **ten actual primes** with multiplier 32. It begins at $121287475711$, ends at $4267423675129862554614751$, and every vertex is $31\bmod96$. It also shows why further tests matter. Following the forced prime divisors from the first vertex supplies 13 twice and 37 twice, ruling the chain out of this particular unitary-perfect family. [Primality, recurrence and collision certificates](WidthFiveChain.lean)

## Reproduce

The archive contains the pinned source chain, Lean modules, dependency manifest, attribution and replay instructions. The public verification record lists the checked declarations and their axioms. [Source and replay archive](ExponentFiveSources.zip) · [Verification record](verified.json)
