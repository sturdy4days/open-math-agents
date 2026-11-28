"""Enumerate (t, q, z) with q | 2^t+1 and z² | q+1 by elementary arithmetic."""
import csv
from math import isqrt
from pathlib import Path
from sympy import primerange, isprime

bounds = (1000, 5001)
rows = []
for t in primerange(*bounds):
    for k in range(1, 2001):
        q = 2 * k * t + 1
        if not isprime(q) or pow(2, t, q) != q - 1:
            continue
        for z in primerange(5, min(isqrt(q + 1), 200) + 1):
            if (q + 1) % (z * z) == 0:
                rows.append((t, q, z))
                break
        else:
            continue
        break
out = Path(__file__).with_name("witnesses.csv")
with out.open("w", newline="") as f:
    writer = csv.writer(f)
    writer.writerow(("t", "q", "z"))
    writer.writerows(rows)
print("tested primes", len(list(primerange(*bounds))), "excluded", len(rows))
print(rows[:12])
