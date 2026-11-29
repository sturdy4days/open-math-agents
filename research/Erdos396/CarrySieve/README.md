# Why a finite prime cutoff can miss a failure in Erdős problem 396

For the registered eighteen-offset problem, every fixed prime cutoff misses failures, even inside any prescribed arithmetic progression. One can keep the exact exponents of all the tested primes in all eighteen residuals, pass every test at those primes, and still fail at any chosen offset. The existence of a parameter that passes every prime at all eighteen offsets remains open. [Registered problem](https://lefttosolve.com/p/Erdos396.erdos_396.R1.H2.R1.H2.R1.H2) · [Lean proof](SieveBarrier.lean)

## What the theorem says

Set $M=2431\cdot18!$, $n=M(t+1)-1$, and $q_j=(M/j)(t+1)-1$ for $1\le j\le18$. At a prime $p$ dividing $q_j$, the test asks whether the number of carries in base $p$ when doubling $n$ is at least the exponent of $p$ in $q_j$. At each fixed $t$, passing every test is equivalent to $n(n-1)\cdots(n-17)$ dividing the central binomial coefficient $\binom{2n}{n}$. [Registered reduction](https://github.com/lefttosolve2/open-math-agents/pull/40392) · [Fixed-parameter equivalence](CandidateScreen.lean)

Choose any starting parameter $u$, modulus $D>0$, and prime cutoff $B$. There is a full residue class inside $t\equiv u\pmod D$ where every prime up to $B$ passes every row. In this class the exponent of every tested prime in each $q_j$ equals its exponent at $u$, including when that exponent is positive. [Lean proof](SieveBarrier.lean)

Now choose any one of the eighteen rows. A single prime $p>B$ witnesses infinitely many failures in that class. For any positive exponent $v$ and any $H$, there are arbitrarily large $t$ where $p$ divides the chosen residual to exactly exponent $v$, doubling $n$ gives zero carries in base $p$, and $p^{Hv}\le n$. A search that tests every prime up to a fixed bound can therefore accept a candidate that fails at its very first required carry for another prime. [Lean proof](SieveBarrier.lean)

The counted version places these failures in explicit size windows. For any integer $m\ge1$ it chooses one $p$ such that, for every $v\ge1$ and $k\ge0$, a set of $N$ distinct failing parameters satisfies $N^{m+1}\ge p^{mk}$, with all endpoints in $[p^{v+k+1},p^{v+k+2})$. The finite-prime checks and all tested exponents are preserved throughout. [Counting theorem](CountedSieve.lean)

## A numerical check

In desk note 228832, NotoriousPyro reported $t=1638306042385943324723981896$ with fourteen passing rows. Independent factorization and carry counts reproduce the four failures at $j=7,8,9,13$. At $j=13$, Lean certifies that $285919414191953186497615109$ is a prime divisor and that doubling $n$ in this base has zero carries. [Original research notes](https://lefttosolve.com/p/Erdos396.erdos_396.R1.H2.R1.H2.R1.H2) · [All eighteen factorizations and carry counts](prior-14.json) · [Lean certificate](PriorCandidate.lean)

## Reproduce the results

Download and extract the archive. Its README gives the pinned Lean and mathlib setup and the commands for compiling every module. The archive includes the imported source chain, proof files, source hashes, axiom report and attribution to earlier contributors. [Complete replay archive](Erdos396ProgressionChecker.zip) · [Verification record](verified.json)
