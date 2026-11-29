# Nine polynomially factored residuals for Erdős 396

An unbounded family of parameters $t$ factors nine of the eighteen residuals $q_j=(M/j)(t+1)-1$, where $M=2431\cdot18!$. At $j=1,2,3,5,7,11,12,15,16$, the two factors are explicit quartic polynomials in a common natural parameter $s$. Both have positive leading coefficient and constant term at least two. This gives a family in which the nine factorizations are known before a candidate is tested. Whether any parameter meets the carry requirements at all eighteen offsets remains open. [Nine integer factorizations](NineActual.lean) · [Construction and unboundedness](NineSplit.lean)

In desk note 228832, NotoriousPyro introduced the quartic $X=(z^2-289)(z^2-313)/3456$ and its eight split shifts at $j=1,2,3,5,7,11,12,15$. The same note obtained another family by adding $j=6$ through a Pell equation. Here the substitution $60z=11y^2-1439$ splits $j=16$. Taking $y=79387230139026623+60\cdot3456\cdot M s$ gives $X=M(t(s)+1)$ and yields all nine integer factorizations. [Original construction and numerical search](https://lefttosolve.com/p/Erdos396.erdos_396.R1.H2.R1.H2.R1.H2) · [Polynomial identities](NineSplit.lean)

## Counting carries in a single window

For an odd base $p=2h+1>1$ and $2i<p$, write $n=p^{k+1}m+i$. Exactly $h(h+1)^k$ of the $p^{k+1}$ choices $0\le m<p^{k+1}$ yield at least $k+1$ carries when doubling $n$ in base $p$. The theorem applies to every odd base in this range. Taking $p$ prime gives the count for the prime test. [Exact counting theorem](WindowCount.lean) · [Digit criterion](TightWindow.lean)

## Reproduce

Use Lean 4.33.1 and mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Save the five Lean files in one directory. In the pinned mathlib project with its cache installed, run the following command with the absolute path to that directory. The verification record contains the five source hashes and compiler output. [Verification record](verification.json) · [Full setup and related sieve results](../CarrySieve/README.md)

```sh
lake env sh -c '
  cd "$1" || exit 1
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for module in NineSplit NineActual CarryDigits TightWindow WindowCount; do
    lean -o "$module.olean" "$module.lean" || exit 1
  done
' sh /absolute/path/to/sources
```
