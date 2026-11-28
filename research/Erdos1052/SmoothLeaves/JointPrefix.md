# Joint constraints on the simple prime factors at exponent 19

Write $a=v_2(n)$ and assume $a\ge22$. In the model of
[SmoothLeaves.md](SmoothLeaves.md), let $S$ be the ordinary prime support
after removing the simple primes forced from $3^{19}+1$. Then at least four
members of $S$ are at most 127, at least five are at most 283, and at least
six are at most 863. If $a\equiv4\pmod8$ and $71\nmid n$, all five of
17, 47, 53, 107 and 127 divide $n$. These are necessary conditions.

The reproducible computation uses the same exact product interval and the
same single-parent and 3-adic conditions as the charged leaf bound. Its
finite search and the connection to the chain partition are recorded here.

Choose cutoffs $T<H$. Factor $p+1$ for each prime $p\le H$, discarding
a saturated odd divisor other than 3 or a repeated divisor greater than 3.
A possible vertex $p\le T$ requires every divisor $q>3$ of $p+1$ to be
an earlier possible small vertex. Enumerate the small support in ascending
order. An included $p$ consumes all these children and $v_3(p+1)$ units.
No child can be spent twice, and 17 is unavailable as a child when it
divides the seed $2^a+1$. A partial small product above $3^{14}/2^{22}$
already rules out the prefix.

At a complete prefix, let $F$ be the included children still free and let
$b$ be the remaining three-adic budget. Partition the forest into chains by
choosing one child for each nonleaf. If a large parent has small children,
choose a small child. Each chain in the part above $T$ therefore starts
either at a smooth leaf above $T$, or at a first parent next to a chosen
small child. The first parents have disjoint full masks of small children,
even when a parent has additional unchosen children. Every first parent at
most $H$ is in the sieve list. Its charged chain upper bound at an assigned
budget $t$ includes the first parent and all subsequent vertices on that
chain. A first parent above $H$ has chain bound at most
$(H+2)/H$, since a chain starting at $p$ has bound
$(p+1)/(p-1)$.

For the least available member of $F$, maximize over each listed first
parent consuming it, removing that parent's entire small mask and allocating
its chain budget. The remaining case multiplies by $(H+2)/H$ and removes
only this child. At $F=\varnothing$, use the charged smooth-leaf product at
the unspent budget, with the same geometric bounds for omitted leaves as in
the earlier screen. Every valid chain partition is covered by this
recurrence. A total upper below $3^{14}/(2^{22}+1)$ excludes the prefix.
All product bounds are rounded outward to integer multiples of
$10^{-12}$. The printed counts bound hypothetical supports and are not
counts of unitary perfect numbers.

Reproduce the unrestricted count and the two short exclusion certificates
by running from this directory:

```sh
python joint_forest_screen.py --cutoff 1000 --horizon 16000
python joint_forest_screen.py --cutoff 500 --horizon 8000 --seed17 --absent 71
python joint_forest_screen.py --cutoff 500 --horizon 8000 --seed17 --absent 71 107
python joint_forest_screen.py --cutoff 500 --horizon 8000 --seed17 --absent 71 127
```

The unrestricted run enumerates 58,562 prefixes after pruning by the lower
product, leaving 3,166. The seed-17 run with 71 absent enumerates 944 and
leaves 17. Excluding 107 as well gives a maximum upper of 1.139654113029
over 480 prefixes. Excluding 127 along with 71 gives a maximum upper of
1.138243563283 over 473 prefixes. Both are below the required 1.140348400986….
