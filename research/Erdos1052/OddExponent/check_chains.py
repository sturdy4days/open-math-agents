"""Verify the signed chain input by ordinary integer factor tests, with no third-party packages."""
from collections import Counter
import csv
from math import isqrt
from pathlib import Path
w=Path(__file__).resolve().parent
seed={67:3, 661:3, 17:67, 331:661, 83:331, 7:83}
def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
for z,p in seed.items():
    assert prime(z) and prime(p)
    assert (1+p**(11 if p==3 else 1)) % z == 0
seen=set()
reasons=Counter()
with (w/'chains.csv').open() as src:
    for row in csv.DictReader(src):
        t,q,z=[int(row[j]) for j in ('t','q','z')]
        chain=[int(x) for x in row['chain'].split()]
        assert t not in seen and 1000<t<5001 and prime(t) and chain[0]==q
        assert all(p>3 and prime(p) for p in chain+[z])
        assert (2**t+1)%q==0
        assert all((p+1)%r==0 for p,r in zip(chain,chain[1:]))
        p=chain[-1]
        if row['reason']=='square':
            assert (p+1)%(z*z)==0
        else:
            assert row['reason']=='shared' and seed[z]!=p and (p+1)%z==0
        reasons[row['reason']]+=1
        seen.add(t)
assert len(seen)==169
print(len(seen),'verified distinct exclusions',dict(reasons))
