"""Check six explicit missing-edge templates and all 77 star forests on twelve vertices."""
from itertools import combinations
MASK=158495020111019088292975255562
# Each entry is (center, leaves) in the graph of MISSING target edges.
TEMPLATES=[
 [(0,[1]),(2,[3]),(4,[5]),(6,[7]),(8,[9])],
 [(0,[1,3]),(4,[5]),(6,[7]),(8,[9])],
 [(1,[0,2,4]),(3,[7]),(5,[6])],
 [(0,[1,3]),(5,[4,6]),(8,[7,9])],
 [(1,[0,2,4,7]),(5,[6])],
 [(1,[0,2,4]),(7,[3,6,8])]]
def partitions(n,start=1):
    if n==0:yield []
    for i in range(start,n+1):
        for tail in partitions(n-i,i):yield [i]+tail

def check():
    profiles=[]
    for forest in TEMPLATES:
        pts=[]
        for c,leaves in forest:
            pts += [c]+leaves
            for v in leaves:assert MASK>>(11*min(c,v)+max(c,v))&1
        assert len(set(pts))==len(pts)
        profiles.append(sorted((len(leaves) for _,leaves in forest),reverse=True))
    total=indep=blue=0
    for sizes in partitions(12):
        total+=1
        nontrivial=[n for n in sizes if n>=2]
        if len(nontrivial)<=2:
            assert 12-len(nontrivial)>=10
            indep+=1
            continue
        rem=sorted([n-1 for n in nontrivial[:-1]],reverse=True)
        assert any(len(rem)<=len(t) and all(a<=b for a,b in zip(rem,t)) for t in profiles),sizes
        blue+=1
    assert total==77
    print(f'Verified six hole templates and {total} star-forest types: {indep} have ten independent leaves or isolates; the remaining {blue} have a blue copy after deleting a largest center.')
if __name__=='__main__':check()
