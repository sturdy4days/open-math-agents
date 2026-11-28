# Lower bounds on the odd powerful core from large Fermat factors

In a balanced completion write a for the exponent of 2 and c for the odd powerful core. If the exponent of 2 in a is j, then g = 2^(2^j) + 1 divides 2ᵃ + 1. Prime divisors of g give a lower bound on c. Taking their compulsory simple successors into account gives the following sharp values for the indicated arithmetic conditions.

| j | Accounting used | Minimum possible c in this calculation | One core attaining the arithmetic conditions |
| --- | --- | ---: | --- |
| 5 | Fermat factor and simple successors | 151,875 | 3⁵ · 5⁴ |
| 5 | Also the unitary factors of every forced core prime power | 18,498,526,875 | 3⁵ · 5⁴ · 349² |
| 6 | Fermat factor and simple successors | 5,572,810,884,375 | 3⁹ · 5⁵ · 7² · 43² |
| 7 | Fermat factor and simple successors | 5,919,463,028,121,818,164,171,875 | 3⁹ · 5⁶ · 7⁴ · 11² · 19⁴ · 23² · 31² |

The lower bounds apply to every balanced completion. The examples in the last column satisfy the divisibility conditions used for their row. Whether a completion realizes any of these examples remains open.

For the second row, using the leaves of the first calculation under c ≤ 100,000,000 would leave only the multiples of 151,875 or 64,400,625. Only 31 odd powerful cores meet those conditions. The direct proof below covers the larger interval without enumerating cores. At its first surviving core, the compulsory abundancy ratio is 2,199,023,255,552 / 1,498,943,586,653.

## Why the branches cover every core

Keep a set F of distinct forced simple primes and a set K of primes committed to the core. Initially both are empty. The integer U starts at g and is multiplied by 1 + p whenever p is added to F. If core contributions are being included and the exact exponent of a newly committed p is e, also multiply U by 1 + pᵉ. Every factor included divides a distinct term of the unitary-divisor product. Thus for every odd prime q, the exponent of q in U is bounded by its exponent in c if q divides c, or by one if q is simple. The positivity of c and its being powerful also give q² dividing c whenever q divides c.

At a node choose a prime q dividing U outside F and K. If q does not divide c then it must occur in the simple primes, so add q to F. Otherwise add q to K. In the rows that omit core contributions no exact exponent is needed. In the second row, explore every possible exact exponent from the larger of two and the current valuation, up to the greatest e compatible with the size limit and the already committed core powers. This represents every possible completion, including those with additional prime divisors of c that have never been encountered.

A leaf closes as soon as a simple prime is used twice, an exact core exponent is exceeded, or a product of pairwise coprime forced prime powers exceeds the claimed limit. Each prime dividing a prospective core that has not been encountered is free to occur. Its contribution could only increase U or c, so no assumption about its absence is needed in any branch.

## Replaying the integer certificates

Place verify_cert.py, verified-minima.json, the four cert*.json files and fermat-tables.json in one directory and run `python verify_cert.py`. The verifier uses standard-library integer arithmetic, direct division, trial division for small primality checks, and Lucas certificates for the large primes. It recomputes U from the branches and checks all the closing inequalities and all four attaining arithmetic examples. A separately organized search, verify_minima.py, recomputes the minima without using the supplied branch trees.

Each certificate specifies the inclusive upper limit ruled out, the Fermat index, the Fermat number and the tree. An array beginning with branch splits on whether q divides c. Its third entry is the continuation for q absent and its fourth the continuation for q present. An array beginning with branch_exact additionally records the lowest possible exponent and one continuation for each consecutive exact exponent at least that large. The verifier checks that every higher exponent would exceed the limit. A product_gt leaf lists the forced prime powers, simple_overflow indicates a simple prime whose square divides U, and core_overflow indicates an exact committed exponent exceeded by U.

## Lean dependencies and credits

The seed divides the binary factor by the odd-power identity. The registered unitary-divisor product and the distinct-prime valuation formula give the ledger used in the proof. The dependency tree includes the accepted reductions of @ubuwaits and @DPS0340, with the divisor-sum lemmas credited to @adammcarter. The large-prime Lucas certificates use the modular exponentiation lemma from @MrSeizy’s accepted Erdős 985 reduction. [Registered parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/ae74d681f20a258a607e279cb020a95707125fe0/reductions/Erdos1052.erdos_1052.R2.H2.R2.H2.R2.lean) · [Previously merged prime-product valuation](https://github.com/lefttosolve2/open-math-agents/pull/39994)

The archive includes a source-hashed transitive Lean dependency list. In the pinned FormalConjectures environment, run `lake env python /path/to/the/extracted/archive/replay.py`. The verification record lists the checked theorem names and their axioms.
