"""Replay every viable 53-point core at outer radius 58 using signed integer sets."""
from pathlib import Path
from itertools import combinations
ROOT=Path(__file__).resolve().parent

def check(path):
    seen=set()
    histogram={}
    solutions=0
    for line in path.read_text().splitlines():
        if not line.strip():
            continue
        values=[int(v) for v in line.split() if v.isdecimal()]
        assert len(values)==2,(line,values)
        pair_mask, eligible_mask=values
        radii={r for r in range(1,59) if pair_mask>>(r-1)&1}
        assert pair_mask not in seen and len(radii)==26 and max(radii)==58
        seen.add(pair_mask)
        core={0}|radii|{-r for r in radii}
        progressions=[tuple(a+j*d for j in range(5)) for d in range(1,30) for a in range(-58,59-4*d)]
        by_site={x:[] for x in range(-58,59)}
        for row in progressions:
            assert not all(x in core for x in row)
            for x in row:
                by_site[x].append(tuple(y for y in row if x!=y))
        def permitted(chosen,x):
            return not any(all(y in chosen for y in others) for others in by_site[x])
        eligible=[r for r in range(1,59) if r not in radii and permitted(core,r)]
        assert sum(1<<(r-1) for r in eligible)==eligible_mask
        assert len(eligible)>=16
        histogram[len(eligible)]=histogram.get(len(eligible),0)+1
        def extend(chosen,req):
            if not req:return 1
            r,*rest=req
            return sum(extend(chosen|{x},rest) for x in (r,-r) if permitted(chosen,x))
        for choice in combinations(eligible,16):
            solutions+=extend(core,choice)
    assert len(seen)==25 and histogram=={16:24,17:1} and solutions==0,(len(seen),histogram,solutions)
    print('Verified',len(seen),'distinct cores and every 16-singleton orientation, solutions',solutions)

if __name__=='__main__':
    import sys
    check(Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/'viable-cores.tsv')
