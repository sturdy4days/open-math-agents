"""Check the core-prime arithmetic screen independently using only Python integers."""
import json
from collections import Counter
from math import isqrt
from pathlib import Path

def prime(n):
    return n>=2 and all(n%p for p in range(2,isqrt(n)+1))
def path_ok(q,path):
    return path and path[0]==q and all(prime(p) and p not in (2,257) for p in path) and all((p+1)%r==0 for p,r in zip(path,path[1:]))

rows=json.loads(Path(__file__).with_name('core-hits.json').read_text())
assert [row[0] for row in rows]==list(range(1,545))
count=Counter()
for j,q,reason,left,right,z in rows:
    assert q==6144*j+1 and q<3348481
    if reason=='composite':
        assert 1<z<q and q%z==0
    elif reason=='order':
        assert prime(q) and z%2 and pow(257,1024*z,q)==1
    else:
        assert path_ok(q,left) and prime(z) and z not in (2,257)
        if reason=='square':
            assert (left[-1]+1)%(z*z)==0
        else:
            assert reason=='shared' and (left[-1]+1)%z==0
            if right=='five':
                assert z==3 and left[-1]!=5
            else:
                assert path_ok(q,right) and len(right)>=2 and right[-1]==z and right[-2]!=left[-1]
    count[reason]+=1
for h,q in [(32,65537),(64,769),(128,7681),(256,25601),(512,40961)]:
    assert prime(q) and pow(257,h,q)==q-1
assert (65537+1)%9==0 and (769+1)%11==0 and (7681+1)%23==0
assert all((q+1)%3==0 for q in [5,11,23,25601,40961])
print('Verified all 544 indices before 3348481:',dict(count),'and all five exponent-level witnesses.')
