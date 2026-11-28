"""Find the exact maximum number of singleton extensions for each 26-pair core."""
import sys
from collections import Counter
from pathlib import Path


def extension_maximum(core_mask, eligible_mask):
    radii = [r for r in range(1, 59) if eligible_mask >> (r-1) & 1]
    full = {r for r in range(1, 59) if core_mask >> (r-1) & 1}
    assert len(full) == 26 and max(full) == 58 and full.isdisjoint(radii)
    core = {0} | full | {-r for r in full}
    options = [signed for r in radii for signed in (r, -r)]
    index = {site: i for i, site in enumerate(options)}

    # Each row prevents taking all of its signed options together. The core
    # already contains every other site of the corresponding progression.
    rows = set()
    blocked_singletons = set()
    for step in range(1, 30):
        for start in range(-58, 59 - 4*step):
            extra = {start + j * step for j in range(5)} - core
            assert extra
            if len(extra) == 1:
                blocked_singletons.add(abs(next(iter(extra))))
            if extra.issubset(index) and not any(-v in extra for v in extra):
                row = sum(1 << index[v] for v in extra)
                assert row.bit_count() >= 2
                rows.add(row)
    assert set(radii) == set(range(1, 59)) - full - blocked_singletons
    minimal = []
    for row in sorted(rows, key=int.bit_count):
        if all(row & old != old for old in minimal):
            minimal.append(row)
    conflicts = [[row ^ (1 << i) for row in minimal if (row >> i) & 1]
                 for i in range(len(options))]

    # First decide the radii with the most constraints. A branch selects one
    # orientation of a radius, or omits it. The witness gives the lower bound.
    order = sorted(range(len(radii)), key=lambda i: len(conflicts[2*i]) + len(conflicts[2*i+1]),
                   reverse=True)
    best = 0
    witness = 0

    def visit(selected, rest, size):
        nonlocal best, witness
        if size > best:
            best, witness = size, selected
        if size + len(rest) <= best:
            return
        viable = []
        for pair in rest:
            values = [v for v in (2*pair, 2*pair+1)
                      if all(selected & row != row for row in conflicts[v])]
            if values:
                viable.append((pair, values))
        if size + len(viable) <= best:
            return
        # A forced orientation brings an obstruction into play early.
        pick = min(range(len(viable)), key=lambda j: len(viable[j][1]))
        pair, values = viable.pop(pick)
        subsequent = [r for r, _ in viable]
        for v in values:
            visit(selected | (1 << v), subsequent, size+1)
        visit(selected, subsequent, size)

    visit(0, order, 0)
    chosen = [v for i, v in enumerate(options) if witness >> i & 1]
    points = core.union(chosen)
    assert len(points) == 53 + best
    assert not any(all(a + j*d in points for j in range(5))
                   for d in range(1, 30) for a in points)
    return best, chosen


if __name__ == '__main__':
    hist = Counter()
    rows = Path(sys.argv[1]).read_text().splitlines()
    for line in rows:
        c, e = line.split()
        best, chosen = extension_maximum(int(c), int(e))
        hist[best] += 1
        print(c, best, *chosen, flush=True)
    print('maximum-singleton histogram', sorted(hist.items()))
