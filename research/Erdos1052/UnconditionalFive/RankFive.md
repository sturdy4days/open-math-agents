# Five distinct repeated odd primes in a unitary-perfect number coprime to 3

Every unitary-perfect number coprime to 3 has at least **five distinct odd prime divisors whose squares divide it**. The exponent of 17 is unrestricted. The theorem is a necessary condition for such a number to exist. [Lean theorem](RankFive.lean) · [Complete proof and replay](RankFive.zip)

Let R be the set of repeated odd prime divisors. Every other odd prime divisor p has exponent one and is 1 modulo 3. If p were 2 modulo 3, then p + 1 would supply 3 in the unitary-divisor product, contradicting coprimality. When a simple prime divides the successor of another simple prime, it has at most one such supplier. Two distinct suppliers would force its square to divide n. These simple primes form descending chains after choosing one simple divisor of each successor that has one. The chains and the unitary-divisor product give

$$
2 \leq \frac{1025}{1024} \prod_{r\in R}(1+r^{-2})\prod_{p\in L} C(p).
$$

Here L is a finite set of terminal simple primes. Every prime factor of p + 1 at a terminal is either 2 or in R. The factor 1025/1024 uses the previously verified lower bound on the exponent of 2. Ordinarily C(p) is (p + 1)/(p − 1). The successive possible suppliers of 7, 13 and 103 give the sharper values 512/411, 448/411 and 416/411, respectively. At 103 the smallest possible supplier is at least 823. At 13 the supplier is 103 or at least 181. At 7 the supplier is 13 or at least 55. [Earlier prime-chain argument and binary exponent bound](https://github.com/sturdy4days/open-math-agents/blob/4a3bca9f3eedf7d948b867d0c1b26214792206c3/research/Erdos1052/FiveRepeated/FiveRepeated.md)

For each terminal put v = (p + 1)/2. Distinct terminals give distinct v, each supported on the primes in R and 2. The sum of their reciprocals is bounded by the finite geometric-product estimate obtained from 2 and the members of R. In each case the proof handles an explicit finite set of possible v separately. The product of the remaining gains is bounded by 1/(1 − T), where T bounds the remaining reciprocal sum. Branching on the smallest undecided prime covers every support of cardinality at most four. In each terminal case these upper bounds give a strict inequality below two.

| Size of R | Cases checked | Largest number of explicitly treated values of v |
| ---: | ---: | ---: |
| 0 | 1 | 3 |
| 1 | 3 | 8 |
| 2 | 8 | 19 |
| 3 | 26 | 70 |
| 4 | 97 | 168 |

The theorem uses the registered definition Erdos1052.IsUnitaryPerfect. The included Python audit reconstructs the partition of all candidate supports and checks all 135 rational inequalities using integer arithmetic. The Lean proofs independently establish coverage and each strict inequality in the kernel.

## Sources

The binary-exponent input uses the argument credited in TwoAdic242.lean and Adam Carter’s public Lean reduction. The prime-chain argument has its antecedent in Graham’s classification of unitary-perfect numbers with squarefree odd part. Maciejewski studies the full balance equation with explicit finite bounds on source components. The archive preserves the original upstream problem statement and source credits, including the reduction by @adammcarter and the support lemmas attributed to @596050. [Graham’s paper](https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf) · [Maciejewski’s preprint](https://arxiv.org/abs/2605.20475)

## Reproduction

The archive includes 49 Lean sources, a hash manifest, five case tables, the generator and the independent arithmetic audit. Use the Lean 4.33.1 formal-conjectures checkout at 9097e2f90e66d2f6244209cb1c07f7120d17ec53, with FormalConjecturesUtil built. From that checkout run `lake env python /path/to/RankFive/replay.py`. Run `python /path/to/RankFive/audit_covers.py` to check the finite data. [Recorded verification](verified.txt)
