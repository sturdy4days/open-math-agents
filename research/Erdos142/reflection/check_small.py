"""Count all five-AP-free subsets and compare their reflection defects."""
from collections import Counter
from pathlib import Path
from subprocess import check_output

ROOT = Path(__file__).resolve().parent


def check(length):
    counts = Counter()
    progressions = [
        sum(1 << (start + i*step) for i in range(5))
        for step in range(1, (length-1)//4 + 1)
        for start in range(length - 4*step)
    ]
    for mask in range(1 << length):
        if any(mask & p == p for p in progressions):
            continue
        reflected = int(f"{mask:0{length}b}"[::-1], 2)
        counts[mask.bit_count(), (mask ^ reflected).bit_count() // 2] += 1

    for size in range(length + 1):
        rows = check_output(
            [str(ROOT / "mirror"), str(length), str(size), "0", str(length//2), str(ROOT / "r5.txt")],
            text=True,
        ).splitlines()
        assert len(rows) == length//2 + 1
        for defect, row in enumerate(rows):
            fields = row.split()
            assert int(fields[2]) == defect
            assert int(fields[8]) == counts[size, defect], (length, size, defect, fields[8], counts[size, defect])
    print("Verified every size and defect at length", length, flush=True)


if __name__ == "__main__":
    for length in range(1, 20):
        check(length)
