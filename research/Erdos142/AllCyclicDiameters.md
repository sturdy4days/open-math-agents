# Sharp interval diameters for every positive cyclic modulus

Let \(k\ge4\), let \(p\ge2\) be an integer, and let \(A\subseteq[0,D]\) contain no nonconstant integer arithmetic progression of length \(k\). **Every such set stays progression-free after reduction modulo \(p\) exactly when \(D<T\).** A modular progression has a nonzero common difference and may repeat points. For even \(p\), the first unsafe diameter is \(T=p/2\). For odd composite \(p\), write \(s\) for its least prime divisor. Then

\[
T=\min\left\{\left\lfloor\frac p2\right\rfloor+\left\lfloor\frac{k-1}{2}\right\rfloor,\ p-\frac ps\right\}.
\]

For odd prime \(p\), the first term gives the answer if \(k\le p-2\). The answers for \(k=p-1\), \(k=p\) and \(k>p\) are \(p-1\), \(p+1\) and \(p-1\), respectively. The group of order one has no nonzero step, so every diameter is safe. [Prime cases and infinitely many sharp witnesses](https://github.com/sturdy4days/open-math-agents/blob/f096cbb8ef313e76aa48054e6463f4e09dd2ab2b/research/Erdos142/CyclicDiameter.md)

For example, modulo 15 the smallest bad diameter is \(7+\lfloor(k-1)/2\rfloor\) until it reaches 10. The three-point set \(\{0,5,10\}\) then gives a counterexample at diameter 10 for every \(k>3\): the modular row cycles through these three residues, while their integer representatives cannot contain a longer progression.

## Length three and unconditional cases

For three-term progressions and odd \(p\ge5\), the first unsafe diameter is \(\lfloor p/2\rfloor+1\). With \(p=2b+1\), the three points \(0,b,b+1\) give an ordinary progression-free witness. At modulus three the threshold is 5. In \([0,4]\), picking all three residues forces 2, a choice of 0 or 3, and a choice of 1 or 4. Each of the four triples is an ordinary progression. At diameter 5, \(\{0,1,5\}\) has all residues and avoids an integer three-term progression. Even moduli retain the threshold \(p/2\) for length three. For lengths at most two, every diameter is safe. Together these cases cover every natural progression length and every positive modulus.

## Distinct and repeating rows

As long as \(D<p\), choose representatives of a modular row in \([0,D]\) and let \(0<d<p\) be the residue step. Integer increments are \(d\) and \(d-p\). If only one occurs, the row already gives an ordinary integer progression. If both occur and the \(k\) representatives are distinct, then its last \(k-1\) members must avoid the interval \([D+1+d-p,d)\). Counting the remaining sites yields \(2D\ge p+k-3\). For odd \(p\) this gives the first term of the minimum. Its sharp examples use the interleaved sequence described in the prime companion.

If a row repeats a residue, the interval must contain representatives of its entire additive coset. Put \(g=\gcd(d,p)\). The coset consists of all residues congruent to the start \(a\) modulo \(g\), including \((a\bmod g)+p-g\). Hence \(D\ge p-g\). The positive divisor \(g<p\) is at most \(p/s\), giving the second term of the minimum. When \(k>s\), its sharp example is the subgroup \(0,p/s,\ldots,(s-1)p/s\), whose \(s\) points are too few to contain an integer \(k\)-term progression. When \(k\le s\), the half-modulus construction already achieves the smaller threshold. The Lean proof checks the crossover and its equality cases.

For an even modulus \(p=2m\), diameter below \(m\) forces every modular midpoint equation to lift to the ordinary midpoint equation. At diameter \(m\), the two points \(0,m\) support modular rows of any length with step \(m\). Over the integers the same two points contain no progression of length at least three.

## Reproduction

`AllCyclicDiameters.lean` imports the signed, adjacent `CyclicDiameter.lean`. From the pinned Formal Conjectures checkout `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, use Lean 4.33.1 with Mathlib built. In the directory containing both files, prepend that directory to the project's `LEAN_PATH`, compile `lean -o CyclicDiameter.olean CyclicDiameter.lean`, then run `lean AllCyclicDiameters.lean`. The declarations `interval_lifting_iff` and `exact_counterexample_all_lengths` give the general equivalence and a counterexample at every first unsafe diameter. An independent enumeration checked both sides of the threshold in 2,058 finite instances, spanning moduli 2 through 43 and lengths 3 through four beyond each modulus. The finite cardinality and coset arguments are kernel checked. These thresholds sharpen the embedding used in the event's reduction. [Embedding reduction](https://github.com/lefttosolve2/open-math-agents/pull/32923)
