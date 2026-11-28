"""Independent finite checks for the two-deletion five-term compression formula."""
from collections import Counter
from itertools import combinations
from math import comb


def five_patterns(length):
    """Bit masks for the nonconstant five-term progressions in a short interval."""
    for step in range(1, (length - 1) // 4 + 1):
        for start in range(length - 4 * step):
            yield sum(1 << (start + i * step) for i in range(5))


def weighted_candidates(length):
    """Enumerate the three positive gap signatures when the input is AP-free."""
    for step in range(1, length // 4 + 1):
        for increments in ((1,), (2,), (1, 1)):
            for positions in combinations(range(4), len(increments)):
                gaps = [step] * 4
                for i, inc in zip(positions, increments):
                    gaps[i] += inc
                span = sum(gaps)
                if increments == (1,):
                    weight = step * (length - span - 1)
                elif increments == (2,):
                    weight = comb(step + 1, 2)
                else:
                    weight = step**2
                points = [0]
                for gap in gaps:
                    points.append(points[-1] + gap)
                bits = sum(1 << point for point in points)
                for start in range(length - span):
                    yield bits << start, weight


def direct_counts(length, bits):
    """Reindex all unremoved sites and count progressions directly using shifts."""
    total = Counter()
    minimum_leads = {}
    for first, second in combinations(range(length), 2):
        sites = (x for x in range(length) if x != first and x != second)
        compressed = sum(((bits >> x) & 1) << i for i, x in enumerate(sites))
        least_points = 0
        for step in range(1, (length - 3) // 4 + 1):
            hits = compressed
            for offset in range(1, 5):
                hits &= compressed >> (offset * step)
            total["quintuples"] += hits.bit_count()
            least_points |= hits
        count = least_points.bit_count()
        total["least points"] += count
        removed = bits.bit_count() - compressed.bit_count()
        if removed not in minimum_leads or count < minimum_leads[removed][0]:
            minimum_leads[removed] = count, first, second
    return total, minimum_leads


def main():
    for length in range(5, 11):
        progressions = list(five_patterns(length))
        candidates = list(weighted_candidates(length))
        for bits in range(1 << length):
            if any(bits & p == p for p in progressions):
                continue
            weighted = sum(weight for p, weight in candidates if bits & p == p)
            total, _ = direct_counts(length, bits)
            assert total["quintuples"] == weighted, (length, bits)
    print("All five-AP-free subsets of each interval of lengths 5 through 10 agree.")

    # The one-based bit convention in Left to Solve desk note 180510 uses bit x for x.
    bits = 310849302114372954170374888707774710 >> 1
    assert bits.bit_length() <= 117 and bits.bit_count() == 68
    assert all(bits & p != p for p in five_patterns(117))
    direct, minimum = direct_counts(117, bits)
    weighted = sum(w for p, w in weighted_candidates(117) if bits & p == p)
    assert weighted == direct["quintuples"] == 273567
    assert direct["least points"] == 153682
    assert minimum[0] == (4, 2, 7)
    assert comb(117, 2) * (69 - 67) - 116 * 69 == 5568
    print("68-point witness:", dict(direct))
    print("Minimum distinct least points upon deleting two holes:", minimum[0])


if __name__ == "__main__":
    main()
