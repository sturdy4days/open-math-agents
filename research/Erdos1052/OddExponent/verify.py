"""Stand-alone verification of the reported odd-exponent prime exclusions."""
import csv
from math import isqrt
from pathlib import Path

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

seen = set()
with Path(__file__).with_name("witnesses.csv").open() as source:
    for row in csv.DictReader(source):
        t, q, z = (int(row[name]) for name in ("t", "q", "z"))
        assert 1000 < t <= 5000 and t not in seen and prime(t)
        assert q > 3 and prime(q) and z > 3 and prime(z)
        assert (2**t + 1) % q == 0 and (q + 1) % (z*z) == 0
        seen.add(t)
assert len(seen) == 33
print("Verified 33 distinct prime exclusions in [1001,5000].")
