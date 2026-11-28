"""Explore forced simple factors behind the odd binary exponent."""
from collections import deque
import csv
from math import isqrt
from pathlib import Path
from sympy import factorint, isprime, primerange

folder = Path(__file__).resolve().parent
rows = []
seeds = {67:3, 661:3, 17:67, 331:661, 83:331, 7:83}
for t in primerange(1001, 5001):
    found = False
    for k in range(1, 2001):
        q = 2*k*t + 1
        if not isprime(q) or pow(2,t,q) != q-1:
            continue
        queue = deque([(q, (q,))])
        visited = set()
        while queue:
            p, chain = queue.popleft()
            if p in visited:
                continue
            visited.add(p)
            for z, multiplicity in factorint(p + 1).items():
                if z <= 3:
                    continue
                if multiplicity >= 2 or (z in seeds and seeds[z] != p):
                    reason = "square" if multiplicity >= 2 else "shared"
                    rows.append([t, q, " ".join(map(str,chain)), z, reason])
                    found = True
                    break
                queue.append((z, chain + (z,)))
            if found:
                break
        if found:
            break
with (folder/"chains.csv").open("w",newline="") as f:
    writer=csv.writer(f)
    writer.writerow(("t","q","chain","z","reason"))
    writer.writerows(rows)
print("Prime exclusions with additional forced factors:", len(rows))
print("Longest path:",max(len(r[2].split()) for r in rows),"nodes")
