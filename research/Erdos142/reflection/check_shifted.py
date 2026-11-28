"""Exhaustively check diameter-bounded pointed sets, modulo translation."""
from collections import Counter
from pathlib import Path
from subprocess import check_output

ROOT = Path(__file__).resolve().parent

def check(diameter):
    length = diameter + 1
    counts = Counter()
    progressions = [
        sum(1 << (a + i*d) for i in range(5))
        for d in range(1, diameter//4 + 1) for a in range(length - 4*d)
    ]
    for mask in range(1, 1 << length, 2):
        if any(mask & row == row for row in progressions):
            continue
        for center in range(length):
            if not (mask >> center & 1):
                continue
            pairs = [
                r for r in range(1, min(center, diameter-center) + 1)
                if mask >> (center-r) & mask >> (center+r) & 1
            ]
            if pairs:
                for half in range(max(pairs), diameter//2+1):
                    counts[half, len(pairs), mask.bit_count()] += 1
    for half in range(1, diameter//2 + 1):
        for pairs in range(1, half+1):
            for size in range(2*pairs+1, length+1):
                output = check_output(
                    [str(ROOT/'shifted'), str(half), str(pairs), str(diameter), str(size)], text=True)
                fields = output.splitlines()[-1].split()
                solutions = int(fields[fields.index("solutions")+1])
                assert solutions == counts[half, pairs, size], (diameter, half, pairs, size, solutions, counts[half, pairs, size])
    print("All pointed counts verified through diameter", diameter, flush=True)

if __name__ == "__main__":
    for diameter in range(2, 16):
        check(diameter)
