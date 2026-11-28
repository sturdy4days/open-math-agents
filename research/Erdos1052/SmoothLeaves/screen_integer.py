"""Bound the residual chain product using integers and upward rounding throughout."""
from functools import cache
from math import gcd, prod

SCALE = 10**14
FORCED = (3, 5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917)
FROZEN = prod(FORCED[1:])
MAX_POWER = 26
LAST_MULTIPLIER = 120
DEPTH = 5
BUDGET = 14


def ceildiv(a, b):
    return (a + b - 1) // b


def multiply(x, y):
    return ceildiv(x * y, SCALE)


@cache
def possible_prime(n):
    if n < 2:
        return False
    # Every prime passes. A composite passing the test only enlarges our bound.
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
    return all(n == b or (gcd(n, b) == 1 and pow(b, n - 1, n) == 1) for b in bases)


@cache
def chain_options(q, depth):
    """Return one upper bound for each allowed expenditure of powers of 3."""
    successor = q + 1
    cost = 0
    while successor % 3 == 0:
        successor //= 3
        cost += 1
    if depth == 0:
        full_chain = ceildiv(SCALE * (q + 1), q - 1)
        return tuple(0 if b < cost else full_chain for b in range(BUDGET + 1))

    first_omitted = (LAST_MULTIPLIER + 2) * q - 1
    best = [ceildiv(SCALE * (first_omitted + 1), first_omitted - 1)] * (BUDGET + 1)
    for k in range(LAST_MULTIPLIER, 0, -2):
        parent = k * q - 1
        if parent in FORCED or gcd(k, FROZEN) > 1 or k % q == 0 or not possible_prime(parent):
            continue
        cap = ceildiv(SCALE * (parent + 1), parent - 1)
        if cap <= min(best):
            continue
        best = list(map(max, best, chain_options(parent, depth - 1)))
    return tuple(0 if b < cost else ceildiv((q + 1) * best[b - cost], q)
                 for b in range(BUDGET + 1))


def solve(blocked, budget=BUDGET, seventeen_in_seed=False):
    candidates = {2**u * 3**v - 1 for u in range(1, MAX_POWER + 1) for v in range(budget + 1)}
    leaves = sorted(candidates - set(FORCED) - set(blocked), reverse=True)
    dp = [SCALE] * (budget + 1)
    for q in leaves:
        if not possible_prime(q):
            continue
        weights = chain_options(q, DEPTH)
        if seventeen_in_seed and q == 17:
            weights = (0, 0) + (ceildiv(18 * SCALE, 17),) * (BUDGET - 1)
        assert all(x <= y for x, y in zip(weights, weights[1:]))
        dp = [max([dp[b]] + [multiply(dp[b - k], weights[k]) for k in range(b + 1)])
              for b in range(budget + 1)]

    smallest_mixed = 3 * 2**(MAX_POWER + 1) - 1
    mixed = ceildiv(SCALE * (smallest_mixed + 1), smallest_mixed - 1)
    answer = dp[-1]
    for _ in range(budget):
        answer = multiply(answer, mixed)
    denominator = 3 * 2**MAX_POWER
    return ceildiv(answer * denominator, denominator - 4)


if __name__ == '__main__':
    for blocked, budget in [((17,), 14), ((47, 53), 14), ((47, 71), 14), ((53, 71), 14), ((), 6)]:
        bound = solve(blocked, budget)
        assert bound * (2**22 + 1) < 3**14 * SCALE
        print('absent', blocked, 'budget', budget, 'upper_numerator', bound, 'denominator', SCALE)

    for blocked in ((47,), (53,)):
        bound = solve(blocked, seventeen_in_seed=True)
        assert bound * (2**22 + 1) < 3**14 * SCALE
        print('17 divides seed, absent', blocked, 'upper_numerator', bound, 'denominator', SCALE)
