"""Two-sided interval test for the residual simple prime forest at e=19.

The only inputs from the branch are the saturated primes, a 14-unit budget,
and the necessary residual product interval. No prime divisibility assumptions
are needed in the unrestricted run. The seed17 run assumes 17 | 2^a+1.
"""
import argparse
from fractions import Fraction
from functools import cache
from math import isqrt

import charged_leaf_screen as charged


SCALE = 10**12
HIGH = Fraction(3**14, 2**22)
LOW = charged.TARGET
CUTOFFS = (71, 127, 191, 283, 383, 641, 863, 1151, 2000)


def ceil_div(n, d):
    return (n + d - 1) // d


def scaled(rational):
    return ceil_div(SCALE * rational.numerator, rational.denominator)


def mul_up(left, right):
    return ceil_div(left * right, SCALE)


def candidates(cutoff, horizon, budget):
    """List feasible small vertices and potential first large parents with small children."""
    spf = list(range(horizon + 2))
    for p in range(2, isqrt(horizon + 1) + 1):
        if spf[p] == p:
            for n in range(p * p, horizon + 2, p):
                if spf[n] == n:
                    spf[n] = p
    bits, small, parents = {}, [], []
    for p in range(5, horizon + 1):
        if spf[p] != p or p in charged.FORCED:
            continue
        n, cost, children = p + 1, 0, 0
        while n % 2 == 0:
            n //= 2
        while n % 3 == 0:
            cost += 1
            n //= 3
        if cost > budget:
            continue
        while n > 1:
            q = spf[n]
            n //= q
            if n % q == 0 or q in charged.FORCED or (q <= cutoff and q not in bits):
                break
            if q <= cutoff:
                children |= bits[q]
        else:
            if p <= cutoff:
                bits[p] = 1 << len(small)
                small.append((p, cost, children))
            elif children:
                parents.append((p, cost, children))
    return bits, small, parents


def search(cutoff, horizon, budget, seed17, required, absent, depth):
    bits, small, parents = candidates(cutoff, horizon, budget)
    if not required.issubset(bits) or required & absent:
        raise ValueError("required primes must be eligible and cannot be excluded")
    indices = {bit: p for p, bit in bits.items()}
    terminal = bits[17] if seed17 else 0
    group = {bit: [] for bit in indices}
    for p, cost, children in parents:
        for bit in group:
            if bit & children:
                group[bit].append((p, cost, children))
    far = ceil_div((horizon + 2) * SCALE, horizon)
    masks = {t: sum(bit for p, bit in bits.items() if p <= t) for t in CUTOFFS if t <= cutoff}
    min_count = {t: len(small) + 1 for t in masks}
    present_in_all = (1 << len(small)) - 1
    tested = survived = 0
    greatest_failed_upper = 0

    @cache
    def options(q, available, depth_left):
        """Upper bounds at increasing 3-budgets; the earliest occurrence of a plateau suffices."""
        result = []
        for spent in range(charged.three_cost(q), available + 1):
            upper = scaled(charged.chain_upper(q, depth_left, spent))
            if not result or upper > result[-1][1]:
                result.append((spent, upper))
        return result

    @cache
    def smooth_tail(available):
        # Chains entirely above cutoff start at smooth leaves. All included large leaves
        # and all internal vertices share the same remaining 3-budget.
        dp = [SCALE] * (available + 1)
        for q in charged.leaves():
            if q <= cutoff:
                continue
            old = dp
            choices = options(q, available, charged.DEPTH)
            dp = [max([old[b]] + [mul_up(weight, old[b - t]) for t, weight in choices if t <= b])
                  for b in range(available + 1)]
        power = charged.POWER_LIMIT
        mixed = (1 + Fraction(2, 3 * 2**(power + 1) - 2))**available
        pure = 1 / (1 - Fraction(4, 3 * 2**power))
        return mul_up(dp[available], scaled(mixed * pure))

    @cache
    def upper_tail(free, remaining):
        if not free:
            return smooth_tail(remaining)
        bit = free & -free
        # A free small child without a first parent up to horizon contributes at most
        # the chain bound at horizon+1, even if it has no large parent at all.
        upper = mul_up(far, upper_tail(free ^ bit, remaining))
        for p, cost, children in group[bit]:
            if cost > remaining or children & ~free:
                continue
            # A first parent consumes every small prime dividing p+1. Such masks must
            # be disjoint. Its chosen chain uses a budget distinct from the other chains'.
            for spent, weight in options(p, remaining, depth):
                upper = max(upper, mul_up(weight, upper_tail(free ^ children, remaining - spent)))
        return upper

    def visit(i, on, used, remaining, lower, upper):
        nonlocal tested, survived, present_in_all, greatest_failed_upper
        if lower * HIGH.denominator > HIGH.numerator * SCALE:
            return
        if i == len(small):
            tested += 1
            bound = mul_up(upper, upper_tail(on & ~(used | terminal), remaining))
            if bound * LOW.denominator < LOW.numerator * SCALE:
                greatest_failed_upper = max(greatest_failed_upper, bound)
                return
            survived += 1
            present_in_all &= on
            for threshold, mask in masks.items():
                min_count[threshold] = min(min_count[threshold], (on & mask).bit_count())
            return
        p, cost, children = small[i]
        if p not in required:
            visit(i + 1, on, used, remaining, lower, upper)
        if p in absent or cost > remaining or children & ~(on & ~(used | terminal)):
            return
        visit(i + 1, on | bits[p], used | children, remaining - cost,
              lower * (p + 1) // p, ceil_div(upper * (p + 1), p))

    visit(0, 0, 0, budget, SCALE, SCALE)
    print(f"cutoff={cutoff} horizon={horizon} budget={budget} depth={depth} seed17={seed17}")
    print(f"required={sorted(required)} absent={sorted(absent)} tested={tested} survived={survived}")
    if survived:
        print("always present", [p for p, bit in bits.items() if bit & present_in_all])
        print("minimum number of residual primes up to each threshold", min_count)
    if greatest_failed_upper:
        print(f"greatest upper among prefixes rejected at full depth = {greatest_failed_upper}/{SCALE}")
    return survived


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cutoff", type=int, default=500)
    parser.add_argument("--horizon", type=int, default=8000)
    parser.add_argument("--budget", type=int, default=14)
    parser.add_argument("--depth", type=int, default=1)
    parser.add_argument("--seed17", action="store_true")
    parser.add_argument("--required", type=int, nargs="*", default=[])
    parser.add_argument("--absent", type=int, nargs="*", default=[])
    args = parser.parse_args()
    if not (17 <= args.cutoff < args.horizon and 0 <= args.budget <= 14 and 0 <= args.depth <= 4):
        parser.error("expected 17 ≤ cutoff < horizon, 0 ≤ budget ≤ 14, and 0 ≤ depth ≤ 4")
    if any(x > args.cutoff for x in args.absent + args.required):
        parser.error("all imposed primes must fall within the cutoff")
    search(args.cutoff, args.horizon, args.budget, args.seed17,
           set(args.required), set(args.absent), args.depth)


if __name__ == "__main__":
    main()
