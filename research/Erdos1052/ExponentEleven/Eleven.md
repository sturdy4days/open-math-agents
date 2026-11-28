# Small prime divisors when the only repeated odd prime occurs as 3¹¹

Let $n$ be unitary perfect with $v_3(n)=11$, and suppose every other odd prime factor has exponent one. Then **5 and 11 both divide $n$, and at least two of 19, 23 and 31 divide $n$**. If 19 is absent, all five of 23, 31, 43, 47 and 61 must occur. If 31 is absent, 37 must occur as well as 19 and 23.

Six simple primes $F=\{7,17,67,83,331,661\}$ are already forced by $3^{11}+1$ and successive factorizations of $p+1$. Let $Q$ be the other simple odd prime divisors. The same computation gives the following lower bounds on their count. These exclude both $F$ and 3.

| Upper endpoint $x$ | 31 | 53 | 71 | 127 | 191 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Minimum number of primes of $Q$ up to $x$ | 4 | 5 | 6 | 7 | 8 |

In particular $n$ has at least twelve simple odd prime factors up to 191 when the four members of $F$ in that range are included. These conclusions require no congruence on $a=v_2(n)$. The registered H4 asks for a uniform upper bound on $a$ when $2^{20}\mid a$, which remains open.

## Residual equation

The initial factorization is $3^{11}+1=4\cdot67\cdot661$. The successors $68,662,332,84$ force the other four members of $F$. Cancelling those six simple components from the unitary-perfect identity gives

$$
2^{12}(2^a+1)\prod_{q\in Q}(q+1)=2^a 3^8\prod_{q\in Q}q.
$$

Thus $a\ge12$, and $\sum_{q\in Q}v_3(q+1)=8-v_3(2^a+1)$. In particular, any allowed residual family has budget at most eight in powers of 3. The residual abundancy lies in the narrow interval

$$
\frac{6561}{4097}\ \le\ \prod_{q\in Q}\frac{q+1}{q}
=\frac{6561}{4096}\frac{2^a}{2^a+1}
<\frac{6561}{4096}.
$$

The lower endpoint is approximately 1.60141567. If $2^{20}\mid a$, Lean additionally proves that the residual successors consume all eight powers of 3. The finite tests below use the wider interval for the entire exponent-11 family.

## Checking the prime configurations

Every prime $q\ge5$ in a residual successor $p+1$ belongs to $Q$ and occurs on the right of the identity only once. Thus a second occurrence, in that successor or another, is impossible. Select one such factor as a child for every $p$ that has one. This partitions $Q$ into increasing chains from leaves with successor $2^u3^v$. If $q$ has a larger parent $p$, then $p\ge2q-1$. The product along a chain above and including $q$ is at most $(q+1)/(q-1)$. This follows by multiplying the weight $(q+1)/q$ by the continuation bound at $2q-1$.

The first checker charges $v_3(q+1)$ at each visited vertex. It enumerates leaves with $u\le22$, charges the mixed leaves past that cutoff, and bounds the tail of the pure leaves by a geometric sum. It bounds continuations through at most four explicit parent steps. The same recurrence and tail proof were used for exponent 19. Omitting 5 bounds the residual product above by 1.330669016882, and omitting 11 bounds it above by 1.567720104284. Both are below the required lower endpoint. [Chain calculation and geometric tails](../SmoothLeaves/SmoothLeaves.md)

For the second checker, fix the prime cutoff 500 and the search horizon 10,000. It sieves all small primes and factors their successors, then enumerates the subsets that respect the budget and use each small child at most once. A selected small prime requires every prime factor at least 5 of its successor. If one of those is in $F$, the choice is impossible. The running product of the selected weights supplies a lower bound.

For an upper bound, split the part above 500 into chains. Whenever a large parent has a small child, select a small one as its chain child. Such a first parent consumes *all* its small factors, and its weight and continuation need be counted only once. Other chains wholly above 500 start from a smooth leaf. The checker enumerates the possible first parents through 10,000 and uses $(10002)/(10000)$ to bound a chain starting beyond that horizon. For each choice it records the consumed small primes and splits the remaining powers of 3 between its chain and other chains. Treating each free small child separately beyond the horizon can only enlarge the bound. The subset checker rounds the product outward to multiples of $10^{-12}$ and uses exact rational arithmetic for the chain recurrence.

In the unrestricted run, 267,168 prefixes reached the full-depth test and 3,549 survived. The survivors give the count table and contain both 5 and 11. With those two primes present, the three excluded pairs gave the following exact outcomes. The last column rounds the greatest upper endpoint among full-depth rejections upward to six decimals.

| Both absent | Prefixes reaching full depth | Survived | Upper endpoint |
| --- | ---: | ---: | ---: |
| 19 and 23 | 45,032 | 0 | 1.556272 |
| 19 and 31 | 27,476 | 0 | 1.541011 |
| 23 and 31 | 18,212 | 0 | 1.582418 |

Removing only 19, only 23 and only 31 gives the conditional divisibility results above. A surviving prefix is compatible with the computed interval. Existence of a unitary perfect number extending one remains open.

## Reproduction

Run the following in this directory with Python 3. The script asserts the counts and inclusions and uses only the standard library.

~~~sh
python3 replay11.py
~~~

For the Lean modules, use the pinned Lean 4.33.1 with the repository's registered reduction and the compiled sibling SmoothLeaves directory on LEAN_PATH. Compile Residual11, ElevenBudget, ElevenModel and ElevenAudit in that order with one invocation per module as shown in the sibling instructions. The Lean files derive the identity, the valuation budget and the threshold from the registered hypotheses. The finite classification and its count table use the Python verifier. [Recorded Lean and numerical results](results.txt)
