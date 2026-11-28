"""Recompute both A123365 checkpoint chains using only Python's standard library."""

from math import gcd, isqrt, prod


def small_prime(value):
    return value >= 2 and all(value % d for d in range(2, isqrt(value) + 1))


def scan(cutoff, trial_limit, cubic):
    wheel = prod(q for q in range(2, trial_limit + 1) if small_prime(q))
    kept = 0
    lower = 10**18
    for q in range(5, cutoff, 6):
        accepted = small_prime(q) if q <= trial_limit else gcd(q, wheel) == 1
        if accepted:
            kept += 1
            if cubic:
                lower = lower * q**2 // (q**2 + q + 1)
            else:
                lower = lower * (q - 1) // q
    return kept, lower


if __name__ == "__main__":
    totient = scan(426383, 653, False)
    cubic = scan(542063, 737, True)
    assert totient == (17973, 333333442448086538)
    assert cubic == (22384, 333333912672928850)
    print("Totient factors and lower numerator", *totient)
    print("Cube-density factors and lower numerator", *cubic)
