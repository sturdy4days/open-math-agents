"""Check explicit midpoint witnesses and the limiting interpolation matrix over a prime field."""
from itertools import combinations
from math import comb

PRIME = 1000003


def mod_det(rows, prime):
    matrix = [[value % prime for value in row] for row in rows]
    result = 1
    for col in range(len(matrix)):
        pivot = next((i for i in range(col, len(matrix)) if matrix[i][col]), None)
        if pivot is None:
            return 0
        if pivot != col:
            matrix[col], matrix[pivot] = matrix[pivot], matrix[col]
            result = -result
        result = result * matrix[col][col] % prime
        inverse = pow(matrix[col][col], -1, prime)
        for i in range(col+1, len(matrix)):
            factor = matrix[i][col] * inverse % prime
            for j in range(col+1, len(matrix)):
                matrix[i][j] = (matrix[i][j] - factor * matrix[col][j]) % prime
    return result % prime


def old_vertices(m):
    return [(2**i, i//2) for i in range(2*m+1)]


def line_counts(points):
    counts = {}
    for (_, y), (_, v) in combinations(points, 2):
        counts[y + v] = counts.get(y + v, 0) + 1
    return counts


def limiting_matrix(m):
    counts = line_counts(old_vertices(m))
    ordered = sorted(counts, key=counts.get, reverse=True)
    degree = 2*m
    cols = []
    for j in range(degree + 1):
        upper = max(ordered[:j]) if j else m-1
        cols.append([j**r for r in range(m+1)] + [upper*j**r for r in range(1, m+1)])
    return list(zip(*cols))


if __name__ == "__main__":
    for m in range(1, 16):
        assert sorted(line_counts(old_vertices(m)).values()) == list(range(1, 2*m+1))
        assert bool(mod_det(limiting_matrix(m), PRIME)) == (m >= 2)
    for n in range(3, 14):
        m = (n - 1)//2
        vertices = old_vertices(m)
        if n % 2 == 0:
            vertices.append((2**(2*m+1), 2*m+1))
        # Pair sums are the actual midpoints of the doubled vertex configuration.
        monomials = [(d-j, j) for d in range(n-1) for j in range(d+1)]
        rows = [[(x+u)**a * (y+v)**b for a, b in monomials]
                for (x,y), (u,v) in combinations(vertices, 2)]
        assert len(rows) == comb(n, 2)
        value = mod_det(rows, PRIME)
        assert bool(value) == (n != 4)
        print(n, value)
