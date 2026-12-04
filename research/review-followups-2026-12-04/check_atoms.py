"""Compare the sharp two-atom bound with exhaustive partitions of an integer.

Integer mass partitions of N represent distributions with all probabilities
multiples of 1/N. Rearrangement allows the largest pairing for two such lists
to be checked by taking their decreasing dot product.
"""
from itertools import combinations_with_replacement
from fractions import Fraction


def partitions(total, cap):
    if not total:
        yield ()
    for first in range(min(total, cap), 0, -1):
        for tail in partitions(total - first, first):
            yield (first, *tail)


def sharp_bound(p, q):
    p, q = max(p, q), min(p, q)
    k = 1 // p
    return k * p * q + (1 - k * p) * min(q, 1 - k * q)


if __name__ == "__main__":
    tested = 0
    for total in range(1, 15):
        laws = {}
        for law in partitions(total, total):
            laws.setdefault(law[0], []).append(law)
        for a, b in combinations_with_replacement(laws, 2):
            optimum = max(sum(x * y for x, y in zip(first, second))
                          for first in laws[a] for second in laws[b])
            predicted = sharp_bound(Fraction(a, total), Fraction(b, total))
            assert Fraction(optimum, total * total) == predicted
            tested += 1
    print(f"Verified {tested} pairs of modal masses across denominators 1 through 14.")
