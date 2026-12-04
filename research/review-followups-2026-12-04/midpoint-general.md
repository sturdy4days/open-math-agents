# Curves through all pairwise midpoints

For every $n\geq 3$ except $n=4$, there are $n$ points in the real plane whose $\binom n2$ pairwise midpoints lie on no nonzero polynomial of total degree at most $n-2$. This holds on a nonempty Zariski-open set of configurations, including configurations with no three vertices collinear. For $n=4$, every configuration admits a conic through all its midpoints, allowing a degenerate conic.

The original MathOverflow question asks about arbitrary $n$. A five-point counterexample already disproves the universal assertion. The argument below answers the stronger, fixed-$n$ question for every $n$. The project credits max-otc for the registered three-point disproof. In a subsequent review, sassmama27 gave a five-point witness. This note makes no claim of priority for the classification. [Original question and conjectured classification](https://mathoverflow.net/questions/406682/#comment1042816_406682) · [Petrov’s determinant suggestion](https://mathoverflow.net/questions/406682/#comment1042813_406682) · [Project record](https://lefttosolve.com/p/mo-406682) · [Registered three-point disproof](https://github.com/lefttosolve2/open-math-agents/pull/135964) · [Five-point review by sassmama27](https://github.com/lefttosolve2/open-math-agents/issues/184389#issuecomment-7354041838)

## Odd numbers of vertices

Multiplying every midpoint coordinate by two preserves the degree and existence of a vanishing polynomial, so work with pair sums. For $n=2m+1$, use vertices
$$
P_i=(2^i,\lfloor i/2\rfloor),\qquad 0\le i\le 2m.
$$
Every $x$-coordinate of a pair sum is distinct by binary expansion. There are two vertices at each height $0,\ldots,m-1$ and one at $m$.

For $0\le k<m$, the horizontal lines with pair-sum heights $k$ and $2m-1-k$ have $2k+1$ and $2k+2$ nodes, in that order when $k$ is even and in the opposite order when $k$ is odd. To count the lower line, two different heights contribute four pairs and two vertices at the same height contribute one. To count the upper line, reverse the heights around $m$ and count pairs at sum $k+1$, with a single vertex at reversed height zero.

Thus the horizontal line counts are $2m,2m-1,\ldots,1$, in some order. A polynomial of degree at most $2m-1$ vanishing on these nodes restricts to zero on the first line, and hence has its linear equation as a factor. Divide and apply the same argument on the next line. All $2m$ line equations would have to divide the polynomial, which forces it to be zero. This also proves bijectivity of the evaluation map, since there are exactly as many nodes as monomials.

## One more vertex

Let $n=2m+2$, $m\ge2$. Keep the odd configuration and add $(T,b)$. Write $h_1,\ldots,h_{2m}$ for its old pair-sum heights in order of decreasing count. Set $N_j(y)=\prod_{i=1}^j(y-h_i)$ for $0\le j\le 2m$, with $N_0=1$.

The polynomials of degree at most $2m$ vanishing at the old pair sums form a space of dimension $2m+1$: the evaluation map is already surjective in degree $2m-1$. A basis $Q_j(x,y)$ can be chosen with $x$-degree $d=2m-j$ and leading $x$-coefficient $N_j(y)$. In fact, after removing the first $j$ horizontal lines the remaining lines contain $d,d-1,\ldots,1$ nodes. By the odd-case line argument these nodes admit interpolation in degree at most $d-1$. Interpolate $x^d$ there by $R_j$ and take
$$
Q_j(x,y)=N_j(y)\bigl(x^d-R_j(x,y)\bigr).
$$
For $d=0$, use $R_j=0$. The distinct $x$-degrees establish linear independence.

Evaluate $Q_j$ on the $2m+1$ new pair sums $(T+2^i,b+\lfloor i/2\rfloor)$. Divide column $j$ by $T^{2m-j}$. At each doubled height keep one row, replace the second by the difference of the original two rows divided by their nonzero $x$-separation, and multiply this difference by $T$. As $T\to+\infty$, the first row tends to $N_j(b+k)$, and the difference row tends to $(2m-j)N_j(b+k)$. The lower powers of $x$ disappear from the difference limit. Subtracting the difference row from $2m$ times the first row gives $jN_j(b+k)$. It suffices to show that the following square matrix is invertible for some $b$:
$$
\bigl(N_j(b+k)\bigr)_{k=0,\ldots,m},
\qquad
\bigl(jN_j(b+k)\bigr)_{k=0,\ldots,m-1},
\qquad j=0,\ldots,2m .
$$
Here the two displayed arrays are stacked vertically.

### Reducing the limiting matrix

Each prefix $h_1,\ldots,h_j$ is an interval of consecutive integers. Indeed, each successive pair of lines comes from the next pair of levels $k,2m-1-k$, starting at $k=m-1$ and moving outward. For an even prefix $j=2r$ this interval is $[m-r,m+r-1]$. Its upper endpoint $U_j$, with the convention $U_0=m-1$, therefore satisfies
$$
U_j=m-1+j/2 \quad(j\ {\rm even}),\qquad
U_{2r+1}=m-1+(2r+1)/2+\tfrac12(-1)^{m+r+1}.
$$
For the odd prefix the larger of the two line counts comes first. The upper level $m+r$ comes first precisely when $m-1-r$ is even, by the odd-case count.

Write $a^{\underline r}=a(a-1)\cdots(a-r+1)$ and $a^{\overline r}=a(a+1)\cdots(a+r-1)$. Take forward differences of each array's consecutive rows at $b$, an invertible triangular row operation. Divide column $j$ by $N_j(b)$, taking $b$ sufficiently large to avoid zero denominators. Since $N_j$ is a falling factorial with roots forming an interval, its row of order $r$ becomes
$$
F_r(j)=\frac{\Delta^rN_j(b)}{N_j(b)}
      =\frac{j^{\underline r}}{(b-U_j)^{\overline r}}.
$$
The rows are now $F_r$ for $0\le r\le m$ and $jF_r$ for $0\le r<m$. The identity
$$
jF_r=rF_r+(b+r)F_{r+1}-U_jF_{r+1}
$$
replaces the second family of rows by $U_jF_1,\ldots,U_jF_m$. Multiply each order-$r$ row by $b^r$ and take $b\to+\infty$. The rows $F_r$ become the falling factorials $j^{\underline r}$. Converting this polynomial basis to powers, it suffices to prove that the following $2m+1$ rows are independent when evaluated at $j=0,\ldots,2m$:
$$
1,j,\ldots,j^m,\qquad U_j j,U_j j^2,\ldots,U_j j^m.
$$

### A one-variable interpolation calculation

Suppose $P(j)+U_jQ(j)=0$ on those integers, where $\deg P,\deg Q\le m$ and $Q(0)=0$. On the $m+1$ even nodes the polynomial $P(x)+(m-1+x/2)Q(x)$ vanishes, so for some constant $C$
$$
P(x)+(m-1+x/2)Q(x)= C E(x),\qquad E(x)=\prod_{s=0}^{m}(x-2s).
$$
If $C=0$, the nonzero endpoint fluctuations on the odd nodes force $Q$ to vanish at the $m$ odd nodes as well as at zero. Then $Q=P=0$. Otherwise normalize $C=1$. Comparison of coefficients of $x^{m+1}$ gives $[x^m]Q=2$.

At each odd node the endpoint formula instead requires
$$
Q(2r+1)=2(2r+1)!!(2m-2r-1)!!,\qquad 0\le r<m .
$$
Indeed $E(2r+1)$ has sign $(-1)^{m-r}$, opposite to that of the endpoint fluctuation. Interpolate $Q(x)/x$ on the $m$ equally spaced odd nodes. Taking its order-$(m-1)$ forward difference on the grid of spacing two yields
$$
[x^m]Q=\frac{2}{2^{m-1}(m-1)!}
\sum_{r=0}^{m-1}(-1)^{m-1-r}\binom{m-1}{r}(2r-1)!!(2m-2r-1)!!,
$$
where $(-1)!!=1$. The exponential generating functions of $(2r-1)!!$ and $(2r+1)!!$ are $(1-2z)^{-1/2}$ and $(1-2z)^{-3/2}$. Multiply the first by the second evaluated at $-z$, and put $u=2z$. The displayed coefficient becomes
$$
2[u^{m-1}]\frac{1}{(1+u)\sqrt{1-u^2}}
=2(-1)^{m-1}\sum_{k=0}^{\lfloor(m-1)/2\rfloor}\frac{\binom{2k}{k}}{4^k}.
$$
For even $m$ this is negative. For odd $m\ge3$ it exceeds two. Both contradict $[x^m]Q=2$.

Consequently the limiting matrix is invertible. First choose an integer $b$ sufficiently large so the matrix before the $b$-limit is invertible. With this $b$ fixed, choose an integer $T$ sufficiently large so the actual evaluation matrix on the new nodes is invertible. The only polynomial of degree at most $2m$ vanishing on both the old and the new pair sums is zero. This gives counterexamples for every even $n\ge6$.

There is also a bounded integer search for the two parameters. Put $D=m(2m+1)$. The determinant with rows $N_j(b+k)$ and $jN_j(b+k)$ has degree at most $\sum_{j=0}^{2m} j=D$ in $b$. Choose the first integer from $2m$ through $2m+D$ where it is nonzero. With this value of $b$, the determinant of the actual new evaluations of $Q_j$ has degree at most $\sum_{j=0}^{2m}(2m-j)=D$ in $T$. Choose the first integer from $2^{2m+1}$ through $2^{2m+1}+D$ at which the full monomial evaluation matrix is invertible. Its invertibility is equivalent to that of the new evaluations, since the old evaluations have kernel spanned by the $Q_j$. Both searches terminate by the univariate root bound.

## The exceptional conic and the generic conclusion

For four vertices, their six pair sums group into three complementary pairs with a common center. Translate that center to the origin and write the pairs as $\pm u,\pm v,\pm w$. An even quadratic $ax^2+bxy+cy^2+d$ has four coefficients and only three homogeneous vanishing conditions, one per pair. A nonzero solution exists and cannot be a nonzero constant.

For each other $n\ge3$, the square evaluation determinant is a polynomial in the original vertex coordinates. The construction proves it is not identically zero. Intersecting its nonvanishing locus with the finitely many conditions excluding collinear triples still leaves a nonempty real Zariski-open set. Rational examples in that set exist by density.

## Reproducible finite checks

The accompanying script builds the ordinary monomial evaluation matrix from the actual pair sums. It checks the construction for $3\le n\le13$ using $b=2m+1$ and $T=2^{2m+1}$ in the even case. Modulo $1{,}000{,}003$, its determinants for $n=3,\ldots,13$ are respectively
$$
1000002,\ 0,\ 691200,\ 212505,\ 771576,\ 637883,\ 137761,\ 620145,\ 362758,\ 615049,\ 578970 .
$$
The script also checks the final one-variable matrix modulo this prime for m from 1 through 15. The proof above covers every m. [Verification script](check_midpoint_general.py)
