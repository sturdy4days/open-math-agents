"""Verify 555tery's IRDCS lower bound using only the published 321 rational knot heights.
Usage: python check_interval_heft.py irdcs_full_path_to_current_bounds.zip
Requires Python 3.10+ and g++ or clang++ with C++17 and 128-bit integer support.
"""
from fractions import Fraction as F
from hashlib import sha256
from math import lcm
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import subprocess
import sys
import zipfile

SCALE = 10**12
TARGET = F(35529170735942869507, 36024004000000000000)


def up(value):
    return F(-(-value.numerator * SCALE // value.denominator), SCALE)


def excludes_cheaper_cover(n, target):
    common = lcm(*range(1, n))
    # Integer costs are in units of 1/common. The comparison with target is strict.
    max_cost = (target.numerator * common - 1) // target.denominator
    options = []
    by_point = [0] * n
    by_mod = [0] * n
    for m in range(1, n):
        for a in range(m):
            points = list(range(a, n, m))
            if len(points) < 2:
                continue
            bit = 1 << len(options)
            for i in points:
                by_point[i] |= bit
            by_mod[m] |= bit
            options.append((m, sum(1 << i for i in points)))
    blocked = []
    for m, points in options:
        incompatible = by_mod[m]
        for i in range(n):
            if points & (1 << i):
                incompatible |= by_point[i]
        blocked.append(incompatible)

    def search(uncovered, allowed, budget):
        if budget < 0:
            return False
        if not uncovered:
            return True
        choices = min((row & allowed for i, row in enumerate(by_point)
                       if uncovered & (1 << i)), key=int.bit_count)
        while choices:
            bit = choices & -choices
            j = bit.bit_length() - 1
            choices ^= bit
            m, points = options[j]
            if search(uncovered ^ points, allowed & ~blocked[j], budget - common // m):
                return True
        return False

    return not search((1 << n) - 1, (1 << len(options)) - 1, max_cost)


def main(archive):
    with zipfile.ZipFile(archive) as z:
        data = z.read("irdcs_full_path/current/certificate.json")
    assert sha256(data).hexdigest() == "31ca10c55df5dd7cbe1de3a2daa2767fd780727323d615850382b0bdc36a5da1"
    certificate = json.loads(data)
    y, den = certificate["numerators"], certificate["denominator"]
    n = len(y) - 1
    assert n == 320 and den == 10**8 and min(y) >= 0 and y == y[::-1]
    area = F(sum(a + b for a, b in zip(y, y[1:])), 2 * den * n)
    slopes = [F(n * (b - a), den) for a, b in zip(y, y[1:])]
    variation = sum(abs(b - a) for a, b in zip([0] + slopes, slopes + [0]))
    small_step = area + F(y[0], 20 * den) + variation / 3200
    assert small_step < 1
    grid = sorted({F(j, n*k) for k in range(1, 23) for j in range(n*k//20, n*k+1)})
    assert grid[0] == F(1, 20) and grid[-1] == 1 and len(grid) == 45601
    inputs = (f"{n} {den} {len(grid)}\n" + " ".join(map(str, y)) + "\n" +
              "".join(f"{s.numerator} {s.denominator}\n" for s in grid))
    with TemporaryDirectory() as tmp:
        binary = str(Path(tmp) / "check-heft")
        kernel = Path(__file__).with_name("check_interval_heft_kernel.cpp")
        subprocess.run([os.environ.get("CXX", "c++"), "-O2", "-std=c++17", str(kernel), "-o", binary],
                       check=True, timeout=30)
        out = subprocess.check_output([binary], input=inputs, text=True, timeout=90)
    vals = list(map(int, out.split()))
    assert len(vals) == len(grid) + 2999
    weights = [F(v, den * s.denominator) for s, v in zip(grid, vals)]
    # The maximum of the enlarged chord error is bounded by (b-a)^2/(4*a^3).
    penalties = [up(max(0, w - 1/s)) for s, w in zip(grid, weights)]
    allowance = [F(0)] * len(grid)
    for i, (a, b, wa, wb) in enumerate(zip(grid, grid[1:], weights, weights[1:])):
        if b * max(wa, wb) > 1:
            extra = up((b - a)**2 / (4*a**3))
            allowance[i] = max(allowance[i], extra)
            allowance[i+1] = max(allowance[i+1], extra)
    majorant = [p + e for p, e in zip(penalties, allowance)]
    assert majorant[0] == majorant[-1] == 0
    majorant_area = F(0)
    last = F(0)
    positive_jumps = F(0)
    for a, b, pa, pb in zip(grid, grid[1:], majorant, majorant[1:]):
        majorant_area += (pa + pb) * (b - a) / 2
        slope = (pb - pa) / (b - a)
        positive_jumps += max(0, slope - last)
        last = slope
    positive_jumps += max(0, -last)
    total_variation = 2 * positive_jumps
    tail = area - up(majorant_area) - up(total_variation) / (16 * 3001**2)
    assert tail == TARGET
    finite = {k: area - F(p, SCALE) for k, p in enumerate(vals[len(grid):], 2)}
    exceptions = [k for k, bound in finite.items() if bound < tail]
    assert exceptions == [9, 19, 34]
    for k in exceptions:
        assert excludes_cheaper_cover(k, tail)
    worst = min((bound, k) for k, bound in finite.items() if k not in exceptions)
    print("Spline area", area, "small-step upper bound", small_step)
    print("Majorant integral upper bound", up(majorant_area), "variation upper bound", up(total_variation))
    print("Tail starting at 3001", tail)
    print("Finite minimum outside search exceptions", worst, "excluded lengths", exceptions)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so validation assertions are enabled")
    main(sys.argv[1])
