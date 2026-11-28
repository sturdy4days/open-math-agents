"""Independently check the distinct-odd-prime bounds over exact rationals."""

from fractions import Fraction

from check_1440 import check_cases


if __name__ == '__main__':
    common_bound = Fraction(10_533_228, 10_000_000)
    exact_factor = Fraction(1_000_001, 1_000_000) * Fraction(20_001, 20_000) ** 1_039
    if exact_factor > common_bound:
        raise ArithmeticError('The common rational bound is too small')
    check_cases(common_bound, count_distinct=True)
