"""Check the small binary-root screen and all square and shared-prime contradictions."""
from collections import Counter
from math import isqrt
import json
from pathlib import Path

CUTOFF = 2071393
def prime(n):
    return n >= 2 and all(n % d for d in range(2,isqrt(n)+1))
def is_chain(q,path):
    return path and path[0]==q and all(prime(x) and x not in (2,257) for x in path) and all((x+1)%y==0 for x,y in zip(path,path[1:]))
small = [d for d in range(2,147) if prime(d)]
seen = set()
reasons = Counter()
for d,k,q,kind,path,other,z in json.loads(Path(__file__).with_name('seed-hits.json').read_text()):
    assert q==96*k*d+1 and q < CUTOFF and k >= 241
    assert prime(k) and prime(q) and (q,k,d) not in seen
    assert pow(2,8*k,q)==q-1 and is_chain(q,path) and prime(z) and z not in (2,257)
    if kind=='square':
        assert (path[-1]+1)%(z*z)==0
    else:
        assert kind=='shared' and (path[-1]+1)%z==0
        if other=='five':
            assert z==3 and path[-1]!=5
        else:
            assert is_chain(q,other) and other[-1]==z and len(other)>=2 and other[-2]!=path[-1]
    seen.add((q,k,d))
    reasons[kind]+=1
expected=set()
for k in range(241,(CUTOFF-2)//96+1):
    if any(k%p==0 for p in small):
        continue
    for d in range(1,(CUTOFF-2)//(96*k)+1):
        q=96*k*d+1
        if (pow(2,8*k,q)+1)%q==0:
            expected.add((q,k,d))
assert expected==seen
assert len(seen)==124
print('Checked all',len(expected),'candidate triples below',CUTOFF,'and every obstruction:',dict(reasons))
