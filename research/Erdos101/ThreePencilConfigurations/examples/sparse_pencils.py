"""Build and check integer three-pencil arrangements for a fixed degree d >= 1."""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations, count
from math import comb, gcd
import json


def line(p, q):
    a, b = p[1] - q[1], q[0] - p[0]
    assert a or b
    c = -a * p[0] - b * p[1]
    factor = gcd(a, b)
    if a < 0 or (a == 0 and b < 0):
        factor = -factor
    return a // factor, b // factor, c // factor


def incidence(l, p):
    a, b, c = l
    return a * p[0] + b * p[1] + c == 0


def generate(degree, size):
    assert degree >= 1 and size >= 3
    w = [(i, i ** (degree + 1)) for i in range(1, size + 1)]
    points = list(w)
    lines = {line(a, b) for a, b in combinations(points, 2)}
    assert len(lines) == comb(size, 2)

    def add(p):
        lines.update(line(p, old) for old in points)
        points.append(p)

    anchors = []
    for i in count(1):
        p = (-i, i * i)
        if all(not incidence(l, p) for l in lines):
            anchors.append(p)
            add(p)
            if len(anchors) == 3:
                break

    for q in anchors:
        for p in w:
            l = line(q, p)
            for _ in range(2):
                for t in count(2):
                    x = tuple(q[j] + t * (p[j] - q[j]) for j in range(2))
                    if x not in points and all(not incidence(other, x) for other in lines if other != l):
                        add(x)
                        break
    return {"degree": degree, "size": size, "points": points}


def check(data):
    d, m = data["degree"], data["size"]
    points = [tuple(p) for p in data["points"]]
    assert d >= 1 and m >= 3
    assert len(set(points)) == len(points) == 7 * m + 3
    w = set(points[:m])
    assert w == {(i, i ** (d + 1)) for i in range(1, m + 1)}
    anchors = points[m:m + 3]
    assert len(set(line(*pair) for pair in combinations(anchors, 2))) == 3
    assert all(not incidence(line(*side), p) for side in combinations(anchors, 2) for p in w)
    lines = {}
    for p, q in combinations(points, 2):
        lines.setdefault(line(p, q), set()).update((p, q))
    assert max(map(len, lines.values())) == 4
    pencils = [{line(q, p) for p in w} for q in anchors]
    assert all(len(pencil) == m for pencil in pencils)
    assert all(a.isdisjoint(b) for a, b in combinations(pencils, 2))
    spokes = set.union(*pencils)
    assert {l for l, incident in lines.items() if len(incident) >= 3} == spokes
    assert all(len(lines[l]) == 4 and len(lines[l] & w) == 1 for l in spokes)
    assert all(sum(p in lines[l] for l in spokes) == 3 for p in w)
    eta = Fraction(1, 8)
    assert m >= eta * len(points)
    return {"degree": d, "W": m, "S": len(points), "four_point_lines": len(spokes),
            "fiber_size": 1, "rich_lines_at_each_W_point": 3, "eta": str(eta),
            "local_degree_below_threshold": 3 < eta * len(points),
            "degree_d_root_bound": d * (d + 1),
            "ordinary_lines": sum(len(incident) == 2 for incident in lines.values())}


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--degree", type=int, default=2)
    parser.add_argument("--size", type=int, default=12)
    parser.add_argument("--write-points")
    parser.add_argument("--check-points")
    args = parser.parse_args()
    if args.check_points:
        with open(args.check_points) as stream:
            data = json.load(stream)
    else:
        data = generate(args.degree, args.size)
    print(json.dumps(check(data), indent=2))
    if args.write_points:
        with open(args.write_points, "w") as stream:
            json.dump(data, stream, separators=(",", ":"))
            stream.write("\n")
