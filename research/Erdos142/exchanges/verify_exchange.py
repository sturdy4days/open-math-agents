"""Classify the first exchanges reaching six points in the seed's sparse class."""
from itertools import combinations, product
from random import Random

LENGTH = 117
SEED = 310849302114372954170374888707774710 >> 1
PROGRESSIONS = [
    sum(1 << (a + i*d) for i in range(5))
    for d in range(1, 30) for a in range(LENGTH - 4*d)
]


def positions(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length() - 1
        bits ^= low


def find_packing(edges):
    """The search is heuristic. Every returned disjoint packing is checked."""
    best = []
    rng = Random(44)
    for turn in range(70):
        order = edges.copy()
        rng.shuffle(order)
        if turn < 35:
            order.sort(key=int.bit_count)
        chosen = []
        occupied = 0
        for edge in order:
            if not occupied & edge:
                occupied |= edge
                chosen.append(edge)
        if len(chosen) > len(best):
            best = chosen
    assert all(e in edges and e for e in best)
    assert all(not (a & b) for a, b in combinations(best, 2))
    assert len(best) >= 7
    return best


def free(bits):
    return all(bits & p != p for p in PROGRESSIONS)


def main():
    assert SEED.bit_count() == 68 and free(SEED) and len(PROGRESSIONS) == 1653
    sparse_holes = [x for x in range(2, LENGTH, 5) if not (SEED >> x) & 1]
    assert len(sparse_holes) == 20
    candidates = []
    triples = 0
    for triple in combinations(sparse_holes, 3):
        triples += 1
        added = sum(1 << x for x in triple)
        # Every member of this family must lose an old point if the triple is kept.
        edges = [p & SEED for p in PROGRESSIONS if (p & (SEED | added)) == p]
        packing = find_packing(edges)
        if len(packing) >= 8:
            continue
        # Seven disjoint supports and at most seven deletions give precisely
        # one deletion in each support, with none available elsewhere.
        for choice in product(*(positions(edge) for edge in packing)):
            dropped = sum(1 << x for x in choice)
            if all(dropped & edge for edge in edges):
                candidates.append((added, dropped))
    assert triples == 1140 and len(candidates) == 1
    added, dropped = candidates[0]
    assert list(positions(added)) == [7, 47, 77]
    assert list(positions(dropped)) == [3, 13, 29, 38, 43, 59, 81]
    core = (SEED & ~dropped) | added
    assert free(core) and core.bit_count() == 64
    extra = [
        x for x in range(LENGTH)
        if not ((SEED | added) >> x) & 1 and free(core | (1 << x))
    ]
    assert extra == [9]
    print("1,140 triples, one possible set of seven removals.")
    print("The two qualifying sets have sizes 64 and 65. The optional site is 9.")


if __name__ == "__main__":
    main()
