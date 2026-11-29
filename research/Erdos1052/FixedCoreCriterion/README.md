# Composite half-successors at a fixed odd core

Fix an odd powerful integer $c$. This means that every prime divisor of $c$ occurs at least twice. The registered Erdős 1052 step asks for the finiteness of possible exponents $a$ in an equation involving $2^a c$ and a set $S$ of simple primes. Lean proves an exact criterion. The exponents are finite in number if and only if one constant bounds the number of $p\in S$ for which $(p+1)/2$ is composite, across all witnesses for this $c$. Proving that such a constant exists for each eligible $c$ remains open. [Raw arithmetic criterion](CompositeCriterion.lean) · [Witness reconstruction](Completion.lean)

The proof reconstructs a unitary-perfect number from the registered equation. It identifies its binary valuation, repeated prime factors, and simple primes exactly. It then applies the earlier uniform bound for composite half-successors. Closely related earlier work bounds the lengths and number of simple-prime chains, or counts shared rows. [Earlier verified criterion](https://github.com/sturdy4days/open-math-agents/tree/a76b9d2ed12ab715d283958367fc9729261f2a04/research/Erdos1052/CompositeHalfSuccessors) · [Chain bound in #44637](https://github.com/lefttosolve2/open-math-agents/pull/44637) · [Shared-row argument in #104809](https://github.com/lefttosolve2/open-math-agents/pull/104809)

Additional bounds account for the contribution of every simple prime to the power of two. When several $p+1$ have the same odd part $d>1$, that repetition consumes powers already present in $c$. The proved divisibility statement accounts for all repeated odd parts together, including common prime factors across different groups. [Power-of-two bounds](ShiftBudget.lean) · [Parity in a common group](FiberParity.lean) · [Divisibility by repeated odd parts](SharedOddPart.lean)

[Download all sources, credits and replay instructions](FixedCoreCriterion.zip). All 28 Lean modules passed replay, and the axiom audit covered 39 declarations. [Verification](verified.json) · [Source credits](Sources.md)

Archive SHA-256 is `de1f6ccf7e43fd39c4af9c50fcd2e1873ec28e6fd5da2f90016bb980cc4f3c87`.
