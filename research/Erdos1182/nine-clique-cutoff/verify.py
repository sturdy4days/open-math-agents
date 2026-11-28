"""Check the thirteen-vertex refutation and every finite forest embedding."""
from itertools import combinations
from pathlib import Path
import gzip
import hashlib
import json

ROOT = Path(__file__).resolve().parent
MASK = 9444734656926049394710
TARGET = [(i,j) for i,j in combinations(range(11),2) if not (MASK >> (11*i+j)) & 1]
assert len(TARGET) == 41

def var(i,j):
    assert 0 <= i < 13 and 0 <= j < 13 and i != j
    return 1 + 13*min(i,j) + max(i,j)

def check_tokens(values, size):
    assert len(set(values)) == len(values)
    assert all(type(i) is int and 0 <= i < size for i in values)

def origin(tag):
    kind,*args=tag
    root={(0,1)}|{(0,j) for j in range(2,6)}|{(1,j) for j in range(6,10)}
    if kind=='tri':
        a,b,c=args
        check_tokens(args,13)
        return [-var(a,b),-var(a,c),-var(b,c)]
    if kind=='root':
        i,j,on=args
        assert 0<=i<j<11 and on is ((i,j) in root)
        return [var(i,j) if on else -var(i,j)]
    if kind=='red':
        assert args==[11,12]
        return [var(11,12)]
    assert kind=='map' and len(args)==11
    check_tokens(args,13)
    return [var(args[i],args[j]) for i,j in TARGET]

def check_deductions(rows,deductions):
    table=list(rows)
    for clause,hints in deductions:
        assert hints
        true={-v for v in clause}
        assert all(-v not in true for v in true)
        for step,index in enumerate(hints):
            assert 1<=index<=len(table)
            reason=table[index-1]
            assert all(v not in true for v in reason)
            unresolved=[v for v in reason if -v not in true]
            if step+1==len(hints):
                assert not unresolved
            else:
                assert len(unresolved)==1
                true.add(unresolved[0])
        table.append(clause)
    assert table[-1]==[]

def partitions(n,minimum=1):
    if not n:
        yield ()
    for size in range(minimum,n+1):
        for tail in partitions(n-size,size):
            yield (size,*tail)

def blue_embedding(f,n,red):
    check_tokens(f,n)
    assert len(f)==11
    assert all(tuple(sorted((f[i],f[j]))) not in red for i,j in TARGET)

def main():
    file=ROOT/'geometry.json.gz'
    data=json.loads(gzip.decompress(file.read_bytes()))
    rows=[]
    for clause,tag in data['local']:
        assert sorted(clause)==sorted(origin(tag))
        rows.append(clause)
    check_deductions(rows,data['steps'])
    canonical=list(partitions(12))
    assert [tuple(part) for part,_ in data['forests']]==canonical
    for part,witness in data['forests']:
        if part==[2]*6:
            assert witness is None
            continue
        first=0;red=set()
        for size in part:
            red.update((first,j) for j in range(first+1,first+size))
            first+=size
        blue_embedding(witness,12,red)
    red={(2*i,2*i+1) for i in range(6)}|{(2*i,12) for i in range(6)}
    blue_embedding(data['matching'],13,red)
    centers=[2,4];leaves=[0,3,5,6]
    assert all(tuple(sorted((i,j))) not in TARGET for i in centers for j in leaves)
    result=dict(target_mask=str(MASK),local_inputs=len(rows),local_deductions=len(data['steps']),
                local_hints=sum(len(h) for _,h in data['steps']),partitions=len(canonical),
                direct_forest_embeddings=len(canonical)-1,matching_apex_embeddings=1,
                payload_sha256=hashlib.sha256(file.read_bytes()).hexdigest())
    print(json.dumps(result,indent=2))

if __name__=='__main__':
    main()
