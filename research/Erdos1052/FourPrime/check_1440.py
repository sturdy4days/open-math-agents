"""Reproduce an exact upper bound for the component products of a unitary perfect number."""

from fractions import Fraction
from math import isqrt

CUTOFF = 20_000
DONOR_DENOMINATOR = 90
SCALE = 10**12
PIVOTS = (5, 7, 13, 19)
PRICE = Fraction(91, 90)


def odd_primes_below(cutoff):
    flags = bytearray([1]) * cutoff
    flags[:2] = b"\0\0"
    for p in range(2, isqrt(cutoff - 1) + 1):
        if flags[p]:
            indices = range(p * p, cutoff, p)
            flags[p * p :: p] = bytes(len(indices))
    return [p for p in range(5, cutoff) if flags[p]]


def rounded_component(accumulator, prime, exponent, base_cost, donor_cost):
    power = prime**exponent
    numerator = (power + 1) * CUTOFF**base_cost * DONOR_DENOMINATOR**donor_cost
    denominator = power * (CUTOFF + 1) ** base_cost * (DONOR_DENOMINATOR + 1) ** donor_cost
    return (accumulator * numerator + denominator - 1) // denominator


def component_bound(primes, mask, *, count_distinct=False):
    low = {p for bit, p in enumerate(PIVOTS) if mask & (1 << bit)}
    high = set(PIVOTS) - low
    accumulator = SCALE
    for p in primes:
        repeated_exponent = 4 if p == 5 and p in high else 2
        choices = [accumulator, rounded_component(accumulator, p, repeated_exponent, 1, 0)]
        if p % 3 == 1 and p not in high:
            two_part = (p + 1) & -(p + 1)
            cost = 1 if count_distinct else min(7, two_part.bit_length() - 1)
            donors = sum((p + 1) % q == 0 for q in low)
            choices.append(rounded_component(accumulator, p, 1, cost, donors))
        accumulator = max(choices)
    return accumulator, len(low) + int(5 in low)


def check_cases(seed_bound, *, count_distinct=False):
    primes = odd_primes_below(CUTOFF)
    print('mask  accumulator  capacity  upper-bound-in-millionths')
    for mask in range(16):
        accumulator, capacity = component_bound(primes, mask, count_distinct=count_distinct)
        upper = seed_bound * Fraction(accumulator, SCALE) * PRICE**capacity
        if upper >= 2:
            raise ArithmeticError(f'Case {mask} exceeds the required upper bound')
        millionths = (upper * 10**6).__ceil__()
        print(mask, accumulator, capacity, millionths)


if __name__ == '__main__':
    sharp_ceiling = Fraction(107_680_585, 100_000_000)
    seed = (1 + Fraction(1, 2**20)) * Fraction(CUTOFF + 1, CUTOFF) ** 1480
    if seed > sharp_ceiling:
        raise ArithmeticError('The two-adic ceiling is too small')
    check_cases(sharp_ceiling)
