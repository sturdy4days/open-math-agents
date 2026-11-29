# How the unitary divisor sum forces small primes

Let 3 be the only repeated odd prime of a unitary perfect number. Write $n=2^a3^e\prod_{p\in S}p$, where $e\ge2$ and $S$ consists of its other odd prime factors. The unitary divisor sum then gives

$$2=(1+2^{-a})(1+3^{-e})\prod_{p\in S}(1+1/p).$$

Call $p\in S$ terminal when no prime in $S$ divides $p+1$. At a terminal, the odd part of $p+1$ divides $3^e$, so $p+1=2^i3^j$ for nonnegative integers $i,j$. Distinct terminals give distinct pairs $(i,j)$. The divisibility relations between the other primes and their successors give the upper bound

$$\prod_{p\in S}(1+1/p)\ \le\ \prod_{p\text{ terminal}}\left(1+\frac{2}{p-1}\right).$$

For each integer $K\ge0$, the sum of $2/\max(4^K,p-1)$ over the terminals is at most $64\cdot2^{-K}$. The estimate uses $p+1\le2(p-1)$, the bound $\max(4^K,2^{i+j})\ge2^K(4/3)^{i+j}$ and the geometric sum $\sum_{i,j\ge0}(3/4)^{i+j}=16$. The same method bounds $\sum_{p\in S,\,p>4^K}1/(p+1)$ independently of both exponents and of the size of $S$.

## The divisibility by five or seven

Suppose that 5 and 7 are both absent from $S$. If a terminal prime is at most $4^{13}$, then $i,j\le27$. Form all $28^2$ candidates $p=2^i3^j-1$. Retain those greater than 7 for which every prime among 2, 3, 5, 7, 11 and 13 that divides $p$ is equal to $p$. All possible small terminal primes occur in the remaining 389 pairs. Exact rational arithmetic in Lean bounds the product of $1+2/(p-1)$ over that list by $19/10$.

For the larger terminals, the sum of $2/(p-1)$ is at most $64/2^{13}=1/128$. For nonnegative numbers with sum $s<1$, the product of one plus each number is at most $1/(1-s)$. Thus

$$\prod_{p\in S}(1+1/p)\le\frac{19}{10}\frac{128}{127}=\frac{1216}{635}.$$

When $a\ge5$ and $e\ge4$, the divisor identity gives a lower bound of $864/451$, strictly greater than $1216/635$. When $1\le a\le4$, counting powers of 2 gives $|S|\le a$, and every candidate in $S$ is at least 11. Bounding its factor by $12/11$ disposes of each of these four cases. Finally, $3^2+1$ forces 5 when $e=2$, and $3^3+1$ forces 7 when $e=3$.

## When five is absent

Omitting 5, 11 and 17 permits terminal 7, which contributes $4/3$. Removing 11 and 17 removes the factors $6/5$ and $9/8$. The ratio is $80/81$, so the same upper bound applies. A separate finite certificate verifies this list in Lean. For $e\ge3$ and $1\le a\le4$, the factors of $S$ are each at most $8/7$, which gives a contradiction in all four cases. For $e=3$ and $a=5,6,7$, the binary factors force 11, 5, and 43 respectively. In the last case $43+1$ then forces 11. For $a\ge8$ and $e=3$, the lower bound again exceeds $1216/635$.

Consequently, if 5 does not divide $n$, then 7 divides $n$ and at least one of 11 and 17 divides $n$.
