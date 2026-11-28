"""Check the 38-edge graph and the complete RUP refutation from its graph axioms."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import gzip
import hashlib
import json

ROOT = Path(__file__).resolve().parent
ANCHOR = 15445939352381047
TARGET = 72541414338526848631
DENSE_MATRIX = 604831853708092460023990
TARGET_IN_DENSE = [3,4,5,0,1,7,6,11,10,9,8,2]


def index(u,v):
    a,b=sorted((u,v))
    return b*(b-1)//2+a


def edges(n, holes):
    return {(i,j) for i,j in combinations(range(n),2) if not (holes>>index(i,j))&1}


def matrix(n, holes):
    return sum(1<<(n*i+j) for i,j in combinations(range(n),2) if (holes>>index(i,j))&1)


def edge(u,v):
    assert u!=v and min(u,v)>=0 and max(u,v)<17
    return 1+17*min(u,v)+max(u,v)


def axiom(origin):
    label,*a=origin
    if label=='tri':
        i,j,k=a
        assert i<j<k
        return [-edge(i,j),-edge(j,k),-edge(i,k)]
    if label=='anchor':
        i,j=a
        assert 0<=i<j<11 and (i,j) in edges(11,ANCHOR)
        return [-edge(i,j)]
    if label=='red':
        i,j=a
        assert (i,j) in [(11,12),(13,14),(15,16)]
        return [edge(i,j)]
    if label=='map':
        assert len(a)==12 and len(set(a))==12
        return [edge(a[i],a[j]) for i,j in edges(12,TARGET)]
    order=[(11,12),(13,14),(15,16),(11,13),(13,15)]
    p=290+12*order.index(tuple(a[:2]))
    if label=='ordstart':
        assert len(a)==2
        return [p]
    y,z,i=a
    assert 0<=i<11
    p+=i
    u,v=edge(i,y),edge(i,z)
    if label=='ord':
        return [-p,-u,v]
    if label=='ordpositive':
        return [-p,u,v,p+1]
    if label=='ordnegative':
        return [-p,-u,-v,p+1]
    raise ValueError(origin)


def refute(initial, steps):
    rows=list(initial)
    hints=0
    for clause,ids in steps:
        assert ids and len(set(clause))==len(clause)
        asserted={-x for x in clause}
        for j,i in enumerate(ids):
            assert 1<=i<=len(rows)
            row=rows[i-1]
            assert all(x not in asserted for x in row)
            left=[x for x in row if -x not in asserted]
            if j==len(ids)-1:assert not left
            else:
                assert len(left)==1
                asserted.add(left[0])
        rows.append(clause)
        hints+=len(ids)
    assert rows[-1]==[]
    return hints


def star_five():
    witnesses = json.loads((ROOT/'starfive.json').read_text())
    filed = {(k,center,left,rest):f for k,center,left,rest,f in witnesses}
    assert len(filed)==len(witnesses)
    used = set()
    for k in range(6):
        for center in (0,1):
            for left in (range(k+1) if center==0 else [0]):
                for rest in range(11-k):
                    key=(k,center,left,rest)
                    used.add(key)
                    red={(11,12)} | {(0,i) for i in range(1,k+1)}
                    if center:red.add((0,11))
                    for i in range(1,k+1):red.add((i,11 if i<=left else 12))
                    for i in range(k+1,11):red.add((i,11 if i<=k+rest else 12))
                    assert all(not {(i,j),(i,t),(j,t)}<=red for i,j,t in combinations(range(13),3))
                    f=filed[key]
                    assert len(f)==12 and len(set(f))==12 and all(0<=x<13 for x in f)
                    assert all(tuple(sorted((f[i],f[j]))) not in red for i,j in edges(12,TARGET))
    assert used==set(filed)
    return len(used)


def main():
    old=edges(11,ANCHOR)
    new=edges(12,TARGET)
    dense={(i,j) for i,j in combinations(range(12),2) if not DENSE_MATRIX>>(12*i+j)&1}
    assert len(old)==36 and len(new)==38
    assert {(i,j) for i,j in new if j<11}==old
    assert {i for i in range(11) if (i,11) in new}=={1,5}
    assert matrix(11,ANCHOR)==317067392601185368880596673590
    assert matrix(12,TARGET)==2722923792813746204010992452809337130038
    assert set(TARGET_IN_DENSE)==set(range(12))
    assert all(tuple(sorted((TARGET_IN_DENSE[i],TARGET_IN_DENSE[j]))) in dense for i,j in new)
    assert all(tuple(sorted((i,(i+1)%5))) not in new for i in range(5))
    reached={0}
    for _ in range(11):reached |= {w for i,j in new for v,w in [(i,j),(j,i)] if v in reached}
    assert reached==set(range(12))
    nstar=star_five()
    path=ROOT/'three-pairs.json.gz'
    proof=json.loads(gzip.decompress(path.read_bytes()))
    assert (proof['anchor'],proof['target'])==(ANCHOR,TARGET)
    rows=[sorted(axiom(t)) for t in proof['inputs']]
    hints=refute(rows,proof['steps'])
    print(json.dumps(dict(target_matrix=matrix(12,TARGET),edges=len(new),neighbors_of_vertex_eleven=[1,5],
          dense_matrix=DENSE_MATRIX,target_in_dense=TARGET_IN_DENSE,star_profiles=nstar,graph_axioms=len(rows),
          axiom_classes=dict(Counter(t[0] for t in proof['inputs'])),deductions=len(proof['steps']),
          hints=hints,payload_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
          star_sha256=hashlib.sha256((ROOT/'starfive.json').read_bytes()).hexdigest()),indent=2))


if __name__=='__main__':
    main()
