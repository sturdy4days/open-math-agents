"""Classify all 252 five-element red offset sets of cyclic order ten."""
from itertools import combinations, permutations
from verify_bipartite import COORDS, VERTICES, EXCEPTION, target
AVOID={(0,1,2,3,6),(0,1,2,4,5)}
COPIES={
(0,1,2,3,4):[2,9,3,18,4,16,7,15,8,1,0],
(0,1,2,3,5):[7,16,9,18,5,17,8,2,19,1,0],
(0,1,2,4,6):[4,15,6,17,9,13,8,5,19,2,0],
(0,1,2,4,8):[4,15,6,17,7,13,8,3,19,2,0],
(0,1,2,5,6):[3,13,4,18,9,6,5,2,14,1,0],
(0,1,2,5,7):[2,13,4,18,9,6,5,3,14,1,0],
(0,2,4,6,8):[1,11,3,13,5,6,4,7,8,2,0]}

def placements(X):
    return {tuple(sorted((a*x+b)%10 for x in X)) for a in [1,3,7,9] for b in COORDS}

def verify_avoid(X):
    cross=lambda i,j:(i+j)%10 not in X
    # Bounds identical to those in the cut verifier. All cuts except the exceptional pair are blocked.
    for n,cap in [(1,5),(2,3),(3,2)]:
        assert max(sum(all(cross(i,j) for i in A) for j in COORDS) for A in combinations(COORDS,n))<=cap
    # By row/column translations take vertex 10 to 0; it sees all four vertices of the small side.
    small=sorted(EXCEPTION)
    large=sorted(VERTICES-EXCEPTION-{10})
    for row in permutations([i for i in COORDS if cross(i,0)],4):
        options={v:{j for j in COORDS-{0} if all(not target(u,v) or cross(r,j) for u,r in zip(small,row))}
                 for v in large}
        # Hall obstruction certifies all six different opposite-side coordinates cannot be assigned.
        assert any(len(set.union(*(options[v] for v in A)))<len(A)
                   for n in range(1,len(large)+1) for A in combinations(large,n))

def run():
    from verify_bipartite import check
    check()
    covered=set()
    classes=[]
    for offsets in combinations(range(10),5):
        if offsets in covered:continue
        orbit=placements(offsets)
        assert not (covered & orbit)
        covered|=orbit
        if offsets in AVOID:
            verify_avoid(offsets);ok=True
        else:
            m=COPIES[offsets]
            assert len(m)==11 and len(set(m))==11 and min(m)>=0 and max(m)<20
            assert all(not target(i,j) or m[i]//10==m[j]//10 or (m[i]+m[j])%10 not in offsets
                       for i,j in combinations(VERTICES,2))
            ok=False
        classes.append((offsets,len(orbit),ok))
    assert len(covered)==252 and sum(n for _,n,b in classes if b)==80 and len(classes)==9
    print('Verified nine affine classes. Exactly 80 of 252 five-element offset sets avoid the target.')
if __name__=='__main__': run()
