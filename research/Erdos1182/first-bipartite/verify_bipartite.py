"""Check the cut certificate for the 50-edge order-20 bipartite Ramsey obstruction."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse, json

TARGET = 158495020111019088292975255562
VERTICES = set(range(11))
COORDS = set(range(10))
EXCEPTION = {1, 3, 5, 8}

def target(i, j):
    return i != j and not ((TARGET >> (11 * min(i, j) + max(i, j))) & 1)

def cross_blue(i, j):
    return (i + j) % 10 in {4, 5, 7, 8, 9}

def bits(vertices):
    return sum(1 << i for i in vertices)

def check(output=None):
    assert sum(target(i, j) for i, j in combinations(VERTICES, 2)) == 41
    assert min(sum(target(i,j) for j in VERTICES) for i in VERTICES) == 6
    assert sum(not cross_blue(i,j) for i in COORDS for j in COORDS) == 50
    common = lambda A: {j for j in COORDS if all(cross_blue(i,j) for i in A)}
    for k, bound in [(1,5), (2,3), (3,2)]:
        assert max(len(common(A)) for A in combinations(COORDS,k)) == bound
    for A in combinations(COORDS,2):
        if len(common(A)) >= 3:
            assert sum(len(common(A) & common([i])) >= 2 for i in COORDS-set(A)) <= 1
    rows = []
    counts = Counter()
    for word in range(2048):
        left = {i for i in VERTICES if (word >> i)&1}
        right = VERTICES - left
        witness = None
        for A,B in [(left,right),(right,left)]:
            for a,b in [(0,11),(1,6),(2,4),(3,3)]:
                for X in combinations(sorted(A),a):
                    Y = sorted(j for j in B if all(target(i,j) for i in X))
                    if len(Y) >= b:
                        witness = (X,Y[:b],A==right)
                        break
                if witness:break
            if witness:break
        if witness:
            X,Y,flipped = witness
            counts[(len(X),len(Y))] += 1
            rows.append(bits(X) + (bits(Y)<<11) + (int(flipped)<<22))
        else:
            assert left == EXCEPTION or right == EXCEPTION
            assert all(target(i,j) for i in [1,3] for j in [6,9,10])
            assert all(target(i,j) for i,j in [(5,9),(5,10),(8,6),(8,10)])
            rows.append((1<<23) + (int(right==EXCEPTION)<<22))
            counts['exceptional']+=1
    print('Ordered cuts by first obstruction:', dict(counts))
    if output:
        output.write_text('namespace FirstBipartite\n/-- Cut witnesses, indexed by the membership bits of the eleven target vertices. -/\ndef rows : Array Nat := #[\n'+',\n'.join('  '+', '.join(map(str,rows[i:i+12])) for i in range(0,len(rows),12))+'\n]\nend FirstBipartite\n')
    print('Validated the original mask, all 2,048 ordered cuts, and the circulant obstruction.')
if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--write-lean', type=Path)
    check(parser.parse_args().write_lean)
