"""Write a SAT instance for two-phase progression-free alphabets of a given size."""
from pathlib import Path
import sys

def instance(base, width, threshold):
    assert 1 <= width <= base
    clauses = set()
    for phase in (0, 1):
        for first in range(2 * base):
            for step in range(1, (2 * base - 1 - first) // 2 + 1):
                points = (first, first + step, first + 2 * step)
                if any(x % base >= width for x in points):
                    continue
                indices = tuple(sorted(1 + x % base + width * ((x // base + phase) % 2) for x in points))
                clauses.add(tuple(-x for x in indices))
    clauses = sorted(clauses)
    num_inputs = 2 * width
    nvars = num_inputs
    count = {}
    for i in range(1, num_inputs + 1):
        for j in range(1, min(i, threshold) + 1):
            nvars += 1
            count[i, j] = nvars
            prev = [count[i - 1, j]] if j < i else []
            clauses.append(tuple([-nvars, *prev, i]))
            if j > 1:
                clauses.append(tuple([-nvars, *prev, count[i - 1, j - 1]]))
    clauses.append((count[num_inputs, threshold],))
    return nvars,clauses

if __name__ == '__main__':
    base, width, threshold = map(int,sys.argv[1:4])
    nvar,cs=instance(base,width,threshold)
    with Path(sys.argv[4]).open('w') as f:
        print('p cnf',nvar,len(cs),file=f)
        for clause in cs:print(*clause,0,file=f)
