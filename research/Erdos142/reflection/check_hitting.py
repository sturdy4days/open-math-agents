"""Compare the folded-core search with direct enumeration on small intervals."""
from collections import Counter
from pathlib import Path
import re
from subprocess import check_output

ROOT = Path(__file__).resolve().parent


def check(half):
    length = 2 * half + 1
    edges = [
        sum(1 << (a + i*d) for i in range(5))
        for d in range(1, half//2 + 1) for a in range(length - 4*d)
    ]

    def free(mask):
        return all(mask & edge != edge for edge in edges)

    direct_maxima = {}
    if length <= 15:
        half_mask = (1 << half) - 1
        for mask in range(1 << length):
            if free(mask):
                reverse = int(f"{mask:0{length}b}"[::-1], 2)
                full_pairs = (mask & reverse & half_mask).bit_count()
                key = (mask >> half & 1, full_pairs)
                direct_maxima[key] = max(direct_maxima.get(key, 0), mask.bit_count())

    for center in (0, 1):
        histograms = [Counter() for _ in range(half + 1)]
        for chosen in range(1 << half):
            core = center << half
            absent = []
            for radius in range(1, half + 1):
                if chosen & (1 << (radius - 1)):
                    core |= (1 << (half + radius)) | (1 << (half - radius))
                else:
                    absent.append(radius)
            if free(core):
                eligible = sum(free(core | (1 << (half + r))) for r in absent)
                histograms[chosen.bit_count()][eligible] += 1

        for size, histogram in enumerate(histograms):
            output = check_output(
                [str(ROOT / "folded_cores"), str(half), str(center), str(size), "max"],
                text=True,
            )
            reported = {int(n): int(count) for n, count in re.findall(r"eligible (\d+) : (\d+)", output)}
            assert reported == histogram, (half, center, size, reported, histogram)
            if length <= 15:
                match = re.search(r"maximum (\d+) witness (\d+) (\d+)", output)
                expected = direct_maxima.get((center, size))
                assert (int(match[1]) if match else None) == expected, (length, center, size)
                if match:
                    witness = (int(match[2]) << 64) | int(match[3])
                    assert free(witness) and witness.bit_count() == expected
    print("Verified all cores and eligible pairs at length", length, flush=True)


if __name__ == "__main__":
    for half in range(1, 12):
        check(half)
