# Limit supports at a fixed odd core

Fix an odd positive integer $c$ and suppose that there are completions with exponents $a_j\to\infty$. In each completion $S_j$ is a finite set of primes coprime to $2^{a_j}c$ and the registered unitary-divisor balance holds. Discard the finitely many indices with $a_j=0$. Write $\sigma^*(c)$ for the unitary-divisor sum.

## Passing products to the limit

Extract a subsequence along which each membership indicator is eventually constant, by diagonalization over the natural numbers. Let $U$ consist of the eventually present integers. For any fixed finite set, all of its membership indicators agree simultaneously with the limiting ones eventually. The subsequence still has $a_j\to\infty$.

For $f(p)=1+1/p$ and $D=2c/\sigma^*(c)$, finite balance gives

$$D=(1+2^{-a_j})\prod_{p\in S_j}f(p).$$

The available uniform estimate bounds $\sum_{p\in S_j,\ p>2^K}1/(p+1)$ by $(2c+4(K+2))2^{-K}$ for $K\ge2$. It controls the log product because $0<\log f(p)\le 1/p\le 2/(p+1)$. At each fixed cutoff, the finite initial products stabilize exactly. For $a_j\ge K$ this yields

$$0\le \log D-\sum_{p\in U,\ p\le 2^K}\log f(p)\le 2(1+2c+4(K+2))2^{-K}.$$

Sending $K$ to infinity gives $\prod_{p\in U}f(p)=D$. Nonnegative logs make regrouping across finitely many disjoint rays legitimate. If $U$ were finite, eventually $U\subseteq S_j$ and the displayed identity would imply $D\le\prod_{p\in S_j}f(p)<D$. Thus $U$ is infinite. The strict inequality comes from the positive binary factor, even if all extra $S_j$ primes escape to infinity.

## Graph structure and odd prime budgets

Give $U$ a downward edge $s\to y$ exactly when $y\in U$ and $y\mid s+1$. The vertices are odd primes outside $c$. Any odd prime $y\nmid c$ dividing $s+1$ for $s\in U$ eventually belongs to every $S_j$ by finite balance, so it belongs to $U$. Every child satisfies $y\le(s+1)/2<s$. Each vertex has at most one upward parent. Indeed a finite set containing the child and two proposed parents is eventually present in a single completion, whose right-hand valuation at that child is exactly one. Likewise each noncore odd factor in a fixed shift is simple.

For every core prime $\ell$ and finite $V\subseteq U$, valuation of finite balance gives

$$v_\ell(\sigma^*(c))+\sum_{s\in V}v_\ell(s+1)\le v_\ell(c).$$

Here membership of all $V$ holds simultaneously, and dropping the nonnegative binary-seed valuation preserves the inequality. This bounds the number of vertices whose shifts use any odd core factor by $\sum_{\ell\mid c}(v_\ell(c)-v_\ell(\sigma^*(c)))\le\Omega(c)$. The differences are nonnegative whenever a completion exists. No convergence of the prime divisors of the moving binary seed is required.

A terminal is a vertex with no downward child. Its shift has no noncore odd factor by downward closure. Hence, apart from the bounded set just identified, every terminal is a Mersenne prime $2^b-1$. Infinitely many terminals therefore require infinitely many distinct Mersenne primes (and their exponents are prime). One can also check that each fixed limiting terminal is eventually terminal in the finite completions, since the possible divisors of its fixed shift form a finite set.

Now assume there are finitely many terminals. Each vertex has a finite path down to a terminal by strict descent, so the trajectories starting at the terminals and following the unique upward parent cover $U$. Such a trajectory may stop. Two trajectories that ever meet share their subsequent vertices, as the upward parent is a partial function. For each pair of distinct initial trajectories that meets, select its first common vertex and delete the finite prefixes through this vertex as necessary to retain one tail from each eventually coincident class. Remove all finite trajectories and all vertices whose shifts use core factors. More explicitly one can retain one representative of each infinite class and choose a new starting index on each beyond every meeting, beyond the finitely many core uses and beyond its intersections with any finite prefix. The excluded part is finite. The resulting rays are pairwise disjoint. Past those cutoffs a vertex has only the preceding vertex as a child: any second child would descend to another terminal and cause a new first meeting. The single child occurs with valuation one. Consequently each retained edge satisfies

$$x_{n+1}+1=2^{k_n}x_n,\qquad k_n=v_2(x_{n+1}+1)>0.$$

The number of retained rays is at most the number of terminals. It is at least one since $U$ is infinite. If there were exactly one, its Euler product multiplied by the finite exceptional factors would be the rational $D$. The kernel-checked theorem `PrimeRay.no_rational_single_ray` precludes this. Its finite products start at $x_1$, so include the rational factor $f(x_0)$ in the finite multiplier. Thus the finite-terminal alternative requires at least two disjoint infinite pure dyadic rays. No assertion about rational independence of two or more ray products is necessary. A finite upward trajectory and a moving parent that escapes every fixed cutoff cause no issue for this argument.

## Congruences of the rays

On a pure ray starting above 3, every successor $s$ is a prime greater than 3 and $3\nmid s+1$ because its shift is a power of two times a prime greater than 3. Thus $s\equiv1\pmod 3$. Whenever two consecutive vertices are both $1\pmod3$, their step exponent is odd. If the original ray starts at 3, the same reasoning applies beginning with its second successor. Trimming two initial vertices therefore makes every vertex $1\pmod3$ and every exponent odd. No global parity estimate is needed for this ray statement. Separately, `FixedCore.ParityLedger.cofinite_regular` transfers to the whole $U$ by the finite-subset argument, bounding the combined exceptions even in the infinite-terminal case.

`PrimeRay.not_eventually_periodic` prohibits eventual periodicity of the step exponents. For a period block, iterating the block applies the same affine permutation modulo the starting odd prime. Some positive number of blocks revisits zero, contradicting primality and strict increase. In particular on every trimmed ray infinitely many exponents are at least three, yielding infinitely many successors $7\pmod{24}$. Boundedness of the exponents has not been excluded by this argument.

This is a conditional statement about escape at fixed $c$. Passing to the subsequence does not prove that completions with unbounded exponents, either alternative, or any infinite pure dyadic prime ray exists. The analytic, valuation, finite-graph, and ray cross-checks above identify the explicit hypotheses needed in a formal composition.

## A bounded count in a single residue class

For each fixed odd core $c$ and each $h$, there are only finitely many completions with at most $h$ primes $7\pmod{24}$ in their support. If the exponents escaped, take the diagonal limiting support. In the infinite-terminal case infinitely many of its distinct terminals are Mersenne primes $2^b-1$ with $b$ an odd prime, hence are $7\pmod{24}$. In the finite-terminal case each retained prime ray contains infinitely many successors $7\pmod{24}$ by the preceding argument. Membership stability of any $h+1$ such primes contradicts the cap. Thus admissible exponents are bounded. At bounded exponent, the 2-adic balance gives $|S|\le a+1$, as each odd support prime contributes at least one factor of two to its shift. The fixed-rank denominator bound `PrefixGap.bounded_support` then bounds every prime in every such $S$, yielding finitely many completions $(a,S)$.

In fact for each $h$ some finite cutoff $K$ and exponent $A$ suffice to force $h+1$ such primes at most $K$ in *every* completion with $a\ge A$. Otherwise choose, for each $j$, a completion with $a_j\ge j$ and at most $h$ such primes at most $j$. In its diagonal support choose $h+1$ distinct such primes. They eventually belong simultaneously to $S_j$ and all lie below $j$, a contradiction. The argument gives existence, without an effective numerical $K$ or $A$. Every prime $p\equiv7\pmod{24}$ avoids every binary seed $2^a+1$: $2$ is a square modulo $p$ as $p\equiv7\pmod8$, and $-1$ is a nonsquare as $p\equiv3\pmod4$.

The finite-prefix strengthening is now kernel-checked in `class-seven/PrefixSeven.lean`. Its `ClassSeven.uniform_seven_interval` proves, for arbitrary $c,h,L$ with $c$ odd, the existence of a single $N$ such that every balanced completion with $a>N$ has more than $h$ distinct support primes $p\equiv7\pmod{24}$ in $(L,N]$. `ClassSeven.uniform_seven_prefix` gives the version with no prescribed lower endpoint. Both report only `propext`, `Classical.choice` and `Quot.sound`. The Lean proof works by bounding the number of exceptions to $s+1=2q$ uniformly within each downward-closed finite prefix, then using compactness and the finite length of a chain with this fixed multiplier. This gives the same residue-class conclusion independently of the full infinite-terminal/ray decomposition.
