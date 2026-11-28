"""Compare the exact-radius search against direct subsets and signed singleton choices."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from subprocess import check_output
import sys


def verify(executable, radius):
    diameter = 2 * radius + 3

    def progression_free(points):
        for start in points:
            for step in range(1, diameter // 4 + 1):
                if all(start + j * step in points for j in range(1, 5)):
                    return False
        return True

    viable = Counter()
    solutions = Counter()
    for mask in range(1 << (radius - 1), 1 << radius):
        full = {r for r in range(1, radius + 1) if mask & (1 << (r - 1))}
        core = {0} | full | {-r for r in full}
        if not progression_free(core):
            continue
        choices = [r for r in range(1, diameter - radius + 1)
                   if r not in full and progression_free(core | {r})]
        for singles in range(1, min(3, len(choices)) + 1):
            viable[len(full), singles] += 1
            for selected in combinations(choices, singles):
                for signs in product((-1, 1), repeat=singles):
                    points = core | {r * sign for r, sign in zip(selected, signs)}
                    if max(points) - min(points) <= diameter and progression_free(points):
                        solutions[len(full), singles] += 1

    for pairs in range(1, radius + 1):
        for singles in range(1, 4):
            fields = check_output(
                [executable, str(radius), str(pairs), str(diameter), str(singles)],
                text=True).splitlines()[0].split()
            got = (int(fields[1]), int(fields[3]))
            expected = (viable[pairs, singles], solutions[pairs, singles])
            assert got == expected, (radius, pairs, singles, got, expected)
    print(f"Exact radius {radius} verified at diameter {diameter}.", flush=True)


if __name__ == "__main__":
    executable = Path(sys.argv[1] if len(sys.argv) == 2 else "./independent_exact").resolve()
    for radius in range(2, 12):
        verify(executable, radius)
