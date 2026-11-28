"""Rebuild the verifiers and run the complete twelve-vertex proof in a fresh directory."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
import json
import re
import subprocess

root=Path(__file__).resolve().parent
record=json.loads((root/'record.json').read_text())

def decode(row):
    assert len(row)==12 and ord(row[0])-63==12
    result=[0]*12
    for j in range(1,12):
        for i in range(j):
            k=j*(j-1)//2+i
            if (ord(row[1+k//6])-63) & (32>>(k%6)):
                result[i]|=1<<j
                result[j]|=1<<i
    return result

def from_mask(mask):
    graph=[0]*12
    for i,j in combinations(range(12),2):
        if not (mask>>(12*i+j))&1:
            graph[i]|=1<<j
            graph[j]|=1<<i
    return graph

def hole_pattern(g):
    active=[i for i in range(12) if 4095^(g[i]|1<<i)]
    rows=[sum(1<<k for k,j in enumerate(active) if j!=i and not g[i]>>j&1) for i in active]
    return ' '.join(map(str,[len(active),*rows]))

def verified_targets(work):
    targets=[]
    for name,target in record['targets'].items():
        row=(work/name/'target.g6').read_text().strip()
        assert row==target['graph6']
        graph=decode(row)
        assert sum(r.bit_count() for r in graph)==2*target['edges']
        component=1
        for _ in range(12):
            for i in range(12):
                if component>>i&1:component|=graph[i]
        assert component==4095
        report=subprocess.check_output([work/'replay',name],cwd=work,text=True)
        lines=[tuple(map(int,r)) for r in re.findall(r'parents (\d+) toNext (\d+) blue (\d+)',report)]
        assert len(lines)==23 and [sum(r[i] for r in lines) for i in range(3)]==target['totals']
        assert not (work/name/'23.g6').read_bytes()
        print(name, 'checked', target['totals'],flush=True)
        targets.append(graph)
    return targets

with TemporaryDirectory(prefix='twelve-proof-') as folder:
    work=Path(folder)
    for name,digest in record['archives'].items():
        src=root/name
        assert sha256(src.read_bytes()).hexdigest()==digest
        with ZipFile(src) as archive:
            for f in archive.namelist():
                path=Path(f)
                assert len(path.parts)==2 and path.parts[0] in record['targets']
                assert path.name=='target.g6' or re.fullmatch(r'\d{2}\.(g6|proof)',path.name)
            archive.extractall(work)
    subprocess.run(['c++','-O3','-std=c++17',root/'replay.cpp','-o',work/'replay'],check=True)
    subprocess.run(['c++','-O3','-std=c++20',root/'sparse.cpp','-o',work/'sparse'],check=True)
    targets=verified_targets(work)
    assert targets[0]==from_mask(4951760378943817106341316618)
    assert targets[0]==decode(record['targets']['atlas']['graph6'])
    book=[3072]*10+[3071,2047]
    for i,j in combinations(range(4),2):
        book[i]|=1<<j
        book[j]|=1<<i
    graphs=[from_mask(2722259097666408896408169566640439609366),targets[0],book,*targets[1:]]
    patterns=work/'patterns.txt'
    patterns.write_text(''.join(hole_pattern(g)+'\n' for g in graphs))
    log=subprocess.check_output([work/'sparse','21',patterns],cwd=work,text=True)
    assert log.splitlines()==record['sparse_transcript']
    assert log.splitlines()[-1].endswith('children 0')
    print('Covered all minimum-degree-two graphs at the 21-edge cutoff.',flush=True)
