#!/usr/bin/env python3
"""Compare the generated coordinates and all spoke memberships with the Lean certificate."""
from pathlib import Path
import json
import re

base = Path(__file__).resolve().parent
points = json.loads((base/"sample.json").read_text())["points"]
source = (base.parent/"src/SparsePencilSample.lean").read_text()
rows = [(int(x),int(y),int(mask)) for x,y,mask in re.findall(r"⟨(-?\d+), (-?\d+), (\d+)⟩",source)]
if [list(r[:2]) for r in rows] != points or len(points) != 52:
    raise ValueError("The sample and the Lean coordinates differ")


def on_line(x, y, a, b):
    return (b[0]-a[0])*(y-a[1]) == (b[1]-a[1])*(x-a[0])


for x, y, mask in rows:
    expected = sum(1 << (7*i+j) for i,a in enumerate(points[7:10]) for j,b in enumerate(points[:7])
                   if on_line(x,y,a,b))
    if mask != expected:
        raise ValueError(f"Incorrect incidence mask at {(x,y)}")
print(f"Checked {len(points)} coordinates and {21*len(points)} spoke memberships.")
