"""Check the 36-edge graph and the complete RUP refutation from its graph axioms."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import gzip
import hashlib
import json

ROOT = Path(__file__).resolve().parent
ANCHOR = 5383799
TARGET = 15445939352381047
DENSE = 2286572151
TARGET_IN_DENSE = [3,1,2,0,8,4,5,7,10,9,6]


def index(u,v):
    a,b=sorted((u,v))
    return b*(b-1)//2+a


def edges(n, holes):
    return {(i,j) for i,j in combinations(range(n),2) if not (holes>>index(i,j))&1}


def matrix(n, holes):
    return sum(1<<(n*i+j) for i,j in combinations(range(n),2) if (holes>>index(i,j))&1)


def edge(u,v):
    assert u!=v and min(u,v)>=0 and max(u,v)<16
    return 1+16*min(u,v)+max(u,v)


def axiom(origin):
    label,*a=origin
    if label=='tri':
        i,j,k=a
        assert i<j<k
        return [-edge(i,j),-edge(j,k),-edge(i,k)]
    if label=='anchor':
        i,j=a
        assert 0<=i<j<10 and (i,j) in edges(10,ANCHOR)
        return [-edge(i,j)]
    if label=='red':
        i,j=a
        assert (i,j) in [(10,11),(12,13),(14,15)]
        return [edge(i,j)]
    if label=='map':
        assert len(a)==11 and len(set(a))==11
        return [edge(a[i],a[j]) for i,j in edges(11,TARGET)]
    order=[(10,11),(12,13),(14,15),(10,12),(12,14)]
    p=257+11*order.index(tuple(a[:2]))
    if label=='ordstart':
        assert len(a)==2
        return [p]
    y,z,i=a
    assert 0<=i<10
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


def main():
    old=edges(10,ANCHOR);new=edges(11,TARGET);dense=edges(11,DENSE)
    assert len(old)==33 and len(new)==36 and len(dense)==41
    assert {(i,j) for i,j in new if j<10}==old
    assert {i for i in range(10) if (i,10) in new}=={3,6,9}
    assert matrix(10,ANCHOR)==72057645653176374 and matrix(11,DENSE)==9444734656926049394710
    f=TARGET_IN_DENSE
    assert set(f)==set(range(11))
    assert all(tuple(sorted((f[i],f[j]))) in dense for i,j in new)
    assert not any(tuple(sorted((i,(i+1)%5))) in dense for i in range(5))
    reached={0}
    for _ in range(10):reached |= {w for i,j in new for v,w in [(i,j),(j,i)] if v in reached}
    assert reached==set(range(11))
    path=ROOT/'three-pairs.json.gz'; proof=json.loads(gzip.decompress(path.read_bytes()))
    assert proof['lower_target']==TARGET and proof['ordering_anchor']==ANCHOR
    rows=[sorted(axiom(t)) for t in proof['inputs']]
    hints=refute(rows,proof['steps'])
    record=dict(target_matrix=matrix(11,TARGET),edges=len(new),neighbors_of_vertex_ten=[3,6,9],
                target_in_dense=f,graph_axioms=len(rows),axiom_classes=dict(Counter(t[0] for t in proof['inputs'])),
                deductions=len(proof['steps']),hints=hints,payload_sha256=hashlib.sha256(path.read_bytes()).hexdigest())
    print(json.dumps(record,indent=2))

if __name__=='__main__':
    main()
