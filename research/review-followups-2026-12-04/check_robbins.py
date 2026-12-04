"""Exact checks of the two April determinants and the November rational example."""
from fractions import Fraction
from math import factorial, prod


def determinant(rows):
    matrix = [[Fraction(entry) for entry in row] for row in rows]
    value = 1
    for i in range(len(matrix)):
        pivot_row = next((j for j in range(i, len(matrix)) if matrix[j][i]), None)
        if pivot_row is None:
            return 0
        if pivot_row != i:
            matrix[i], matrix[pivot_row] = matrix[pivot_row], matrix[i]
            value *= -1
        pivot = matrix[i][i]
        value *= pivot
        for j in range(i + 1, len(matrix)):
            scale = matrix[j][i] / pivot
            for k in range(i + 1, len(matrix)):
                matrix[j][k] -= scale * matrix[i][k]
    return value


def revert_coeffs(reciprocal):
    result = []
    for n in range(len(reciprocal)):
        series = [1] + [0] * n
        for _ in range(n + 1):
            series = [sum(series[k] * reciprocal[i - k] for k in range(i + 1))
                      for i in range(n + 1)]
        result.append(Fraction(series[n], n + 1))
    return result


def april_reciprocal(limit):
    # f*(1+x+x²f)=1 and g*(1+x²f)=1+x²f−x² in the registered statement.
    f, g = [1], [1]
    for n in range(1, limit + 1):
        f.append(-f[n - 1] - sum(f[k] * f[n - 2 - k] for k in range(n - 1)))
        numerator = (f[n - 2] - int(n == 2)) if n >= 2 else 0
        g.append(numerator - sum(f[k] * g[n - 2 - k] for k in range(n - 1)))
    return g


def signed_bivariate(size):
    # (1−x−y+3xy−xy²−x²y+x²y²)B = 1+xy.
    terms = [(1, 0, -1), (0, 1, -1), (1, 1, 3),
             (1, 2, -1), (2, 1, -1), (2, 2, 1)]
    b = [[0] * size for _ in range(size)]
    for i in range(size):
        for j in range(size):
            b[i][j] = int(i == j and i <= 1) - sum(
                c * b[i - dx][j - dy] for dx, dy, c in terms if dx <= i and dy <= j)
    return [[(-1) ** j * v for j, v in enumerate(row)] for row in b]


def robbins(n):
    return prod(Fraction(factorial(3*i + 1), factorial(n + i)) for i in range(n))


def hankel(sequence, n):
    return determinant([sequence[i:i + n + 1] for i in range(n + 1)])


if __name__ == "__main__":
    max_n = 7
    april = revert_coeffs(april_reciprocal(2 * max_n))
    # Reciprocal of the generating function (1−x)/(1−2x−x²+x³) in JIS Prop. 9.
    november = revert_coeffs([1, -1, -2] + [-1] * (2 * max_n - 2))
    print("n  April-Hankel  April-signed-bivariate  November-Hankel")
    for n in range(max_n + 1):
        sign = (-1) ** (n * (n + 1) // 2)
        actual = hankel(april, n), determinant(signed_bivariate(n + 1)), hankel(november, n)
        assert actual == (sign * robbins(n), robbins(n), sign * robbins(n + 1))
        print(n, *(str(entry) for entry in actual))
