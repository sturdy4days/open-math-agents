"""Check all possible red six-cycles in a degree-seven counterexample at order 21."""
if not __debug__:
    raise SystemExit('The verifier requires Python assertions.')
from pathlib import Path
from itertools import combinations
import json,gzip,hashlib
w=Path(__file__).resolve().parent
targets=[158495020111019088292975255562,9444734656926049394710]
pairs=[(i,j) for i,j in combinations(range(6),2) if (j-i) not in (1,5)]
def profiles():
    def visit(i,row,counts):
        if i==9:
            if counts==[5]*6:yield tuple(row)
            return
        a,b=pairs[i]
        for n in range(6-max(counts[a],counts[b])):
            q=counts[:];q[a]+=n;q[b]+=n
            yield from visit(i+1,row+[n],q)
    yield from visit(0,[],[0]*6)
def canonical(c):
    orbit=[]
    for reflection in [1,-1]:
        for shift in range(6):
            z=[0]*9
            for i,(a,b) in enumerate(pairs):
                new=tuple(sorted(((reflection*a+shift)%6,(reflection*b+shift)%6)))
                z[pairs.index(new)]=c[i]
            orbit.append(tuple(z))
    return min(orbit)
def graph(c):
    cells=[set(p) for j,p in enumerate(pairs) for _ in range(c[j])]
    assert len(cells)==15
    fixed={tuple(sorted((i,(i+1)%6))) for i in range(6)}
    fixed|={(v,6+i) for i,S in enumerate(cells) for v in S}
    free={(i+6,j+6) for i,j in combinations(range(15),2) if cells[i].isdisjoint(cells[j])}
    assert all(sum(i in pair for pair in fixed)==7 for i in range(6))
    return fixed,free
def variable(i,j):
    return 1+21*min(i,j)+max(i,j)
def clause(tag,fixed,free,target):
    kind,*z=tag
    if kind=='tri':
        i,j,k=z
        assert 6<=i<j<k<21 and all(p in free for p in combinations(z,2))
        return sorted(-variable(a,b) for a,b in combinations(z,2))
    if kind=='mindeg':
        i,*s=z
        allowed=sorted(b if a==i else a for a,b in free if i in (a,b))
        assert 6<=i<21 and sorted(set(s))==s and set(s)<=set(allowed) and len(s)==max(0,len(allowed)-4)
        return sorted(variable(i,j) for j in s)
    assert kind=='map' and len(z)==11 and len(set(z))==11 and all(0<=t<21 for t in z)
    mapped={tuple(sorted((z[i],z[j]))) for i,j in combinations(range(11),2) if not target>>(11*i+j)&1}
    assert mapped.isdisjoint(fixed)
    return sorted(variable(i,j) for i,j in (mapped&free))
def verify(cs,deductions):
    rows=list(cs);hints=0
    for row,src in deductions:
        assert len(set(row))==len(row) and src
        imposed={-l for l in row}
        for pos,i in enumerate(src):
            assert 1<=i<=len(rows)
            p=rows[i-1]
            assert all(v not in imposed for v in p)
            undecided=[v for v in p if -v not in imposed]
            if pos+1==len(src):assert not undecided
            else:
                assert len(undecided)==1
                imposed.add(undecided[0])
        rows.append(row);hints+=len(src)
    assert rows[-1]==[]
    return hints
def main():
    c=list(profiles());reps=sorted(set(canonical(z) for z in c))
    data=w/'regular-six-certificates.json.gz';bundle=json.loads(gzip.decompress(data.read_bytes()))
    keys=set();details=[]
    for row in reps:
        fixed,free=graph(row)
        for t,mask in enumerate(targets):
            name='c'+''.join(map(str,row))+'-t'+str(t)
            keys.add(name)
            src,steps=bundle[name]
            clauses=[clause(item,fixed,free,mask) for item in src]
            hints=verify(clauses,steps)
            details.append(dict(profile=row,target=str(mask),inputs=len(src),deductions=len(steps),hints=hints))
    assert set(bundle)==keys
    print(json.dumps(dict(labeled_profiles=len(c),dihedral_classes=len(reps),checks=len(details),
        inputs=sum(r['inputs'] for r in details),deductions=sum(r['deductions'] for r in details),
        hints=sum(r['hints'] for r in details),payload_sha256=hashlib.sha256(data.read_bytes()).hexdigest(),
        cases=details),indent=2))
if __name__=='__main__':
    main()
