# Six distinct repeated odd primes in a unitary-perfect number coprime to 3

Every unitary-perfect number n coprime to 3 has at least six distinct odd prime divisors p with p² dividing n. The result is a necessary condition for existence.

The earlier five-prime theorem reduces the proof to the case where the set R of repeated odd primes has exactly five members. As in that proof, each terminal simple prime p gives a different half v = (p + 1)/2 supported on R and 2. The product of terminal gains and the repeated-prime contributions bounds the unitary-divisor ratio. The argument below improves the allowed gains at small primes. [Five-prime theorem and earlier source credits](https://github.com/sturdy4days/open-math-agents/blob/334ecfa0796a2bcfa7f59b1c963a05b6f15994c1/research/Erdos1052/UnconditionalFive/RankFive.md)

Let C(q) bound the contribution of a chain ending at the simple prime q. The general choice is (q + 1)/(q − 1). If another simple prime p supplies q, both primes are 1 modulo 3 and q divides p + 1. The multiplier (p + 1)/q is therefore 2 modulo 6. For q = 61, the first candidate p = 121 is composite, so p ≥ 487. It follows that C(61) can be reduced to 248/243. For q = 31, either p = 61 or p ≥ 247. This yields C(31) = 256/243. The proof checks analogous inequalities for all 21 listed primes, by checking the few possible small p and bounding every larger p using the decreasing function (p + 1)/(p − 1).

The repeated-support sieve partitions every five-prime set R among 183 possibilities, treating at most 176 smooth halves explicitly in each case. The omitted tail is bounded using the finite sum of reciprocal smooth halves. Every resulting upper bound for the unitary-divisor ratio lies below two. Rounded up to six decimal places, the largest certified upper bound is 1.999991.

## Verification

The theorem SixRank.Sieve.six_repeated_odd uses the registered predicate Erdos1052.IsUnitaryPerfect. The signed five-prime proof supplies the lower bound five. The six-prime step proves the exclusion of every support of cardinality five.

From the pinned formal-conjectures checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53 using Lean 4.33.1 and a built FormalConjecturesUtil, run `lake env python /path/to/RankSix/replay.py`. The standalone audit `python /path/to/RankSix/audit_six.py` verifies all local chain bounds, support branches and exact rational inequalities. [Complete source archive](RankSix.zip) · [Verification record](verified.txt)
