"""Independently compare actual AP masks with the proposed three-hole formula."""
from itertools import combinations
import argparse

def F(z):
    if z <= 0:
        return 0
    m=(z+5)//6
    return m*(m+1)*(z-4*(m-1))//2

def formula(k,n):
    return sum(F(4*k-n-2*e) for e in ((k-1)%6,(k+1)%6))

def checks(k,n):
    progressions=[sum(1 << (a+i*d) for i in range(k)) for d in range(1,(n-1)//(k-1)+1) for a in range(1,n-(k-1)*d+1)]
    bases=[1 << x for x in range(n+1)]
    total=0
    for x,y,z in combinations(range(1,n+1),3):
        h=bases[x]+bases[y]+bases[z]
        hits=all(h&p for p in progressions)
        fits=(x<=k and y-x<=k and z-y<=k and n-z<k and (y-x)%6==(z-y)%6 and (y-x)%6 in (1,5))
        if hits!=fits:raise AssertionError((k,n,x,y,z,hits,fits))
        total+=hits
    assert total==formula(k,n),(k,n,total,formula(k,n))
    return total

def check_four_holes():
    cases=[(1,2,6,9),(1,2,7,12),(1,5,10,15),(1,4,11,18),
           (1,7,14,21),(1,10,17,24),(3,13,20,27),(1,8,19,30)]
    for k,holes in enumerate(cases,start=4):
        n=4*k-4
        assert all(any(a+i*d in holes for i in range(k))
                   for d in range(1,(n-1)//(k-1)+1)
                   for a in range(1,n-(k-1)*d+1))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('maximum',type=int); mx=p.parse_args().maximum
    check_four_holes()
    ncases=0;triples=0
    from math import comb
    for k in range(4,mx+1):
        for n in range(3*k,4*k-3):
            checks(k,n);ncases+=1;triples+=comb(n,3)
    print(f'k=4..{mx}: {ncases} intervals, {triples} ordered hole triples verified')
