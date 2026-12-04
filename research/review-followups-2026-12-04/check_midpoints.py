"""Verify midpoint determinants over the rationals and independently modulo 101."""
from itertools import combinations

from check_robbins import determinant


def matrix(points):
    rows = []
    for (x, y), (u, v) in combinations(points, 2):
        assert (x + u) % 2 == (y + v) % 2 == 0
        a, b = (x + u) // 2, (y + v) // 2
        rows.append([a ** (degree - j) * b ** j
                     for degree in range(len(points) - 1) for j in range(degree + 1)])
    return rows


def mod_det(rows, prime):
    matrix = [[x % prime for x in row] for row in rows]
    value = 1
    for col in range(len(rows)):
        pivot_row = next((i for i in range(col, len(rows)) if matrix[i][col]), None)
        if pivot_row is None:
            return 0
        if pivot_row != col:
            matrix[col], matrix[pivot_row] = matrix[pivot_row], matrix[col]
            value *= -1
        pivot = matrix[col][col]
        value = value * pivot % prime
        for j in range(col + 1, len(rows)):
            scale = matrix[j][col] * pow(pivot, -1, prime)
            matrix[j] = [(x - scale * y) % prime for x, y in zip(matrix[j], matrix[col])]
    return value % prime


if __name__ == "__main__":
    points = [(0, 0), (2, 0), (0, 2), (4, 6), (8, 4), (6, 14)]
    assert all((b[0]-a[0])*(c[1]-a[1]) != (b[1]-a[1])*(c[0]-a[0])
               for a, b, c in combinations(points, 3))
    for n, claimed in [(4, 0), (5, -806400), (6, 45750052454400000)]:
        rows = matrix(points[:n])
        assert determinant(rows) == claimed
        assert mod_det(rows, 101) == claimed % 101
        print(n, len(rows), claimed, claimed % 101)
