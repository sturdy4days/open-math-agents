# Mandatory divisors 5 and 7 for unitary perfect numbers with a single repeated odd prime

Let $n$ be unitary perfect, let $a=v_2(n)$ and $b=v_3(n)$, and suppose that 3 is its only odd prime divisor occurring more than once. Then $35\mid n$ whenever $b\ge674$. In particular every number in the event's registered $b>800$ branch is divisible by 35. The question of uniformly bounding its exponent $a$ remains open.

The proof gives sharper thresholds when both exponents are specified.

| Divisor forced | Sufficient hypotheses |
|---|---|
| $5$ | $a\ge4,\ b\ge7$, or $a,b\ge5$ |
| $7$ | $a\ge8,\ b\ge6$, or $a\ge10,\ b\ge5$ |

At $a,b\ge10$, at least one member of each of the following sets divides $n$.

$$\{11,17,23\},\quad\{11,17,31\},\quad\{11,17,47\},\quad\{11,17,53\},\quad\{11,23,31\}.$$

In particular, if both 11 and 17 are absent, then $23\cdot31\cdot47\cdot53$ divides $n$. All statements above are kernel-checked. Among the five unitary perfect numbers listed by Wall, none has $b\ge5$. Wall reports the earlier result of Subbarao, Cook, Newberry and Weber that every other unitary perfect number has $a\ge10$. Combining this published theorem with the two-exponent results also gives $35\mid n$ for every number in this branch with $b\ge5$. This last use of the historical classification is external to the Lean proof. [Wall, *New unitary perfect numbers have at least nine odd components*](https://www.fq.math.ca/Scanned/26-4/wall.pdf)

## The finite and infinite parts of the estimate

Let $S$ be the prime divisors of $n$ above 3, and write $g(p)=(p+1)/p$. Each nonterminal $p\in S$ chooses the largest prime $q>3$ dividing $p+1$. The unitary divisor product forces $q\in S$. Two distinct parents choosing the same child would force $q^2\mid n$, so this map is injective. The remaining, terminal primes $r$ satisfy $r+1=2^{i+1}3^j$ and have distinct coordinates $(i,j)$.

We assign each prime $q$ a rational number $P(q)\ge1$. For every edge, the finite certificate proves $g(p)P(p)\le P(q)$. Multiplying along the injective map gives

$$\prod_{p\in S}g(p)\ \le\ \prod_{r\text{ terminal in }S}g(r)P(r).$$

The price is the minimum of $q/(q-1)$ and $1+A(q)/10^6$. The integer $A(q)$ comes from a table of prime indices up to 997 and is at least 401. For an edge $p+1=2qt$, two integer comparisons suffice. The first uses the universal estimate $g(p)P(p)\le(p+1)/(p-1)$. If it does not settle the edge, the second compares the two tabulated integers at $p$ and $q$. A certificate on the finite indices proves $qA(q)\ge91000$ whenever the price cap is active. Thus $t\ge12$ always satisfies the first comparison. The remaining values $1\le t\le11$ are checked in `RareChecks.lean`. The linear-optimization and chain computations used to discover the table supply no assumptions to the theorem.

On the $11\times8$ rectangle $0\le i<11$, $0\le j<8$, the full product of candidate-prime prices is below $2468/1000$. Outside the rectangle, a candidate $r=2^{i+1}3^j-1$ contributes at most $1+2(1/2)^i(1/3)^j$. The increments on its two complementary strips sum to at most $6/2^{11}+6/3^8<4/1000$. These estimates give a global product below $2478/1000$ over every finite set of grid points. It includes the prices of the terminals that actually occur and of any selected terminals known to be absent. Absence of 5 or 7 thus divides the upper bound by its full price. Comparing it with the exact identity

$$\left(1+2^{-a}\right)\left(1+3^{-b}\right)\prod_{p\in S}g(p)=2$$

gives the displayed cutoffs and disjunctions. The reusable inequality, `SevenForce.omitted_budget`, applies to every finite set of absent grid points.

## Removing the hypothesis on the 2-part

For the self-contained $b\ge674$ result we use a coarse rank bound. For any fixed set of at most nine positive denominators with $\prod(d+1)/d=2$, each denominator is at most $18^{256}$. To see the inductive step, consider a proper subset of the denominators with product $B$ and numerator $A$. Its ratio is strictly below 2, so $A\le2B-1$. Some remaining denominator must be at most $18B$. Otherwise the sum of the remaining reciprocals $1/(d+1)$ would be below $1/(2B)$, and their complementary product $\prod d/(d+1)=A/(2B)$ would exceed $1-1/(2B)$. Adjoining this denominator at most squares $18B$.

The prime-power components of a unitary perfect number satisfy this exact product identity. Since $18^{256}<3^{674}$, the presence of $3^{674}$ requires at least ten distinct prime factors. Every odd prime-power component has an even successor, which gives the elementary upper bound $\omega(n)\le a+2$. Hence $a\ge8$. Goto previously proved a stronger upper bound for unitary perfect numbers of bounded rank. The elementary argument here supplies a direct kernel proof for this application. [Goto, *Upper bounds for unitary perfect numbers and unitary harmonic numbers*](https://doi.org/10.1216/rmjm/1194275935)

## Prior work and verification

The prime-power product is the Subbarao–Warren identity, formalized in the event root reduction by Adam Carter. The argument with one chosen child of each nonterminal prime and two geometric strips follows Strantalis's reduction. Strantalis excluded the joint absence of 5 and 7 for $a,b\ge5$ and separately reported that 5 is forced for $a,b\ge10$. The price table here establishes individual necessity of 7, stronger thresholds for 5, and the additional missing-prime inequalities. The general cancellation lemma comes from the signed smooth-leaf work. [Strantalis's reduction](https://github.com/lefttosolve2/open-math-agents/pull/40833) · [Previous signed cancellation lemma](https://github.com/sturdy4days/open-math-agents/blob/f8bf0a017118c154ed92a70098ad57cf6bcb885d/research/Erdos1052/SmoothLeaves/ForestPotential.lean)

Use Lean 4.33.1 with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and the registered module `OMAReductions.R_Erdos1052_erdos_1052_R1`. With the official olean directories and this source directory on `LEAN_PATH`, replay the files in the following order.

```sh
for f in RawCaps Caps RareChecks GridBasics GridRows ForestPotential TerminalProduct SmoothGrid WalletBudget RankBound CostBudget ComponentCount LargeExponent PriceEdges Mandatory AuditSeven
do
  lean -o "$f.olean" "$f.lean" || exit 1
done
```

`Mandatory.lean` contains the concrete divisor results. `AuditSeven.lean` prints the axioms of sixteen endpoints and support theorems.
