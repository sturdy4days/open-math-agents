"""Upper bounds on residual e=19 abundancy, charging every visited successor at 3."""
from fractions import Fraction
from functools import cache
from math import gcd, prod

FORCED = {3, 5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917}
SATURATED = prod(FORCED - {3})
BUDGET = 14
POWER_LIMIT = 22
MULTIPLIER_LIMIT = 100
DEPTH = 4
TARGET = Fraction(3**14, 2**22 + 1)


@cache
def possible_prime(n):
    """Reject only with a proper divisor or a Fermat compositeness witness."""
    if n < 2:
        return False
    for base in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == base:
            return True
        if n % base == 0 or pow(base, n - 1, n) != 1:
            return False
    return True


@cache
def three_cost(q):
    n = q + 1
    c = 0
    while n % 3 == 0:
        n //= 3
        c += 1
    return c


@cache
def chain_upper(q, depth, budget):
    """Bound one chain beginning at q, including all factors after the explored prefix."""
    cost = three_cost(q)
    if cost > budget:
        return Fraction(0)
    if depth == 0:
        return Fraction(q + 1, q - 1)
    first_omitted = (MULTIPLIER_LIMIT + 2) * q - 1
    continuation = Fraction(first_omitted + 1, first_omitted - 1)
    for k in range(2, MULTIPLIER_LIMIT + 1, 2):
        if gcd(k, SATURATED) > 1 or k % q == 0:
            continue
        p = k * q - 1
        if p in FORCED or not possible_prime(p):
            continue
        if Fraction(p + 1, p - 1) > continuation:
            continuation = max(continuation, chain_upper(p, depth - 1, budget - cost))
    return Fraction(q + 1, q) * continuation


def leaves():
    return sorted(q for u in range(1, POWER_LIMIT + 1)
                  for v in range(BUDGET + 1)
                  if (q := 2**u * 3**v - 1) not in FORCED and possible_prime(q))


def upper(absent, total_budget=BUDGET, terminal_leaves=()):
    # The forest partitions into disjoint chosen chains, one from each true leaf.
    # Their 3-adic costs add, even when a parent had more children in the original graph.
    dp = [Fraction(1)] * (total_budget + 1)
    for q in leaves():
        if q in absent:
            continue
        values = [chain_upper(q, DEPTH, b) for b in range(total_budget + 1)]
        if q in terminal_leaves:
            # A divisor of the seed cannot also divide a residual successor.
            values = [Fraction(q + 1, q) if b >= three_cost(q) else Fraction(0)
                      for b in range(total_budget + 1)]
        # A plateau may use its smallest budget for the same bound.
        options = [(b, weight) for b, weight in enumerate(values)
                   if weight and (b == 0 or weight > values[b - 1])]
        old = dp
        dp = [max([old[b]] + [old[b - t] * value for t, value in options if t <= b])
              for b in range(total_budget + 1)]
    # Additional mixed leaves each cost at least one and have q+1 >= 3*2^23.
    mixed_tail = (1 + Fraction(2, 3 * 2**(POWER_LIMIT + 1) - 2))**total_budget
    # Further pure leaves have distinct odd exponents u>=23. Sum 2^(1-u) over all
    # such u and use the product lower bound prod(1-x) >= 1-sum(x).
    pure_tail = 1 / (1 - Fraction(4, 3 * 2**POWER_LIMIT))
    return dp[total_budget] * mixed_tail * pure_tail


if __name__ == '__main__':
    for missing in ((17,), (47, 53), (47, 71), (53, 71), ()):
        u = upper(missing)
        print('absent', missing, 'upper', float(u), 'target', float(TARGET))
        print('integer difference', u.denominator * TARGET.numerator - u.numerator * TARGET.denominator)
        if missing:
            assert u < TARGET
        else:
            assert u > TARGET

    six = upper((), total_budget=6)
    assert six < TARGET
    print('residual 3-budget at most 6, upper', float(six))

    for missing in ((47,), (53,)):
        value = upper(missing, terminal_leaves=(17,))
        assert value < TARGET
        print('17 divides seed, absent', missing, 'upper', float(value))
