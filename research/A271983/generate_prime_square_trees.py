"""Reproduce PrimeSquareTrees.json with Python 3 and SymPy.

The search proposes factors. The accompanying Lean file certifies primality
and proves when the resulting square products divide a preimage.
"""

from itertools import combinations
import json
from math import prod
from pathlib import Path

from sympy import isprime


def candidates(primes, coefficients, third_tree):
    found = {}
    for size in range(len(primes) + 1):
        for factors in combinations(sorted(primes), size):
            k = prod(factors)
            for coefficient in coefficients:
                prime = coefficient * k + 1
                if prime in primes or prime in found:
                    continue
                if third_tree and prime % 3 != 2:
                    continue
                if isprime(prime):
                    found[prime] = (coefficient, k, list(factors))
    return found


def make_tree(coefficients, third_tree=False):
    nodes = {} if third_tree else {7: None, 43: None}
    start = 8 if third_tree else 36
    while len(nodes) < 12:
        offered = candidates(nodes, coefficients, third_tree)
        if not offered:
            raise ValueError("The seed list stopped growing")
        for prime in sorted(offered)[:12 - len(nodes)]:
            nodes[prime] = offered[prime]

    final_candidates = candidates(nodes, coefficients, third_tree)
    divisor = start * prod(prime**2 for prime in nodes)
    for prime in sorted(final_candidates, reverse=True):
        if divisor > 10**1000:
            break
        nodes[prime] = final_candidates[prime]
        divisor *= prime**2
    start_phi = 4 if third_tree else 12
    totient = start_phi * prod(prime*(prime - 1) for prime in nodes)
    if min(divisor, totient) <= 10**1019:
        raise ValueError("A product falls short of the asserted bound")
    return {"nodes": list(nodes.items()), "divisor": str(divisor), "totient": str(totient)}


if __name__ == "__main__":
    trees = {
        "12": make_tree((6, 12)),
        "18": make_tree((6, 18)),
        "Five": make_tree((2, 4), third_tree=True),
    }
    Path("PrimeSquareTrees.json").write_text(json.dumps(trees, indent=2) + "\n")
