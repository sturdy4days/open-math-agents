"""Check endpoint-conditioned pointed counts by full enumeration."""
from collections import Counter
from pathlib import Path
from subprocess import check_output
import sys

ROOT = Path(__file__).resolve().parent
PROGRAM = ROOT / (sys.argv[1] if len(sys.argv) > 1 else "pinned")

def check(length):
    counts = Counter()
    aps = [sum(1<<(a+i*d) for i in range(5)) for d in range(1,(length-1)//4+1) for a in range(length-4*d)]
    for mask in range(1<<length):
        if any(mask & edge == edge for edge in aps):
            continue
        for m in range(1,(length-1)//2+1):
            if not (mask>>m & 1):
                continue
            pairs = sum(mask>>(m-r) & mask>>(m+r) & 1 for r in range(1,m+1))
            for width in (0,1,2):
                pins=(1<<width)-1
                pins |= pins << (length-width)
                if mask & pins == pins:
                    counts[m,pairs,mask.bit_count(),width]+=1
    for m in range(1,(length-1)//2+1):
        for p in range(1,m+1):
            for size in range(2*p+1,length+1):
                for width in (0,1,2):
                    args=[length,m,p,size,width]
                    fields=check_output([str(PROGRAM),*map(str,args)],text=True).split()
                    n=int(fields[fields.index("solutions")+1])
                    assert n==counts[m,p,size,width], (args,n,counts[m,p,size,width])
    print("Verified all size, core, centre and endpoint cases at length",length,flush=True)

if __name__=="__main__":
    for length in range(3,15):
        check(length)
