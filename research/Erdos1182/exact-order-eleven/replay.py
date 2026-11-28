"""Compile the standalone verifier and check the complete certificate for the selected target."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import zipfile

w=Path(__file__).resolve().parent
t=sys.argv[1] if len(sys.argv)>1 else 'first'
assert t in ('first','second')
manifest=json.loads((w/(t+'-manifest.json')).read_text())
holes=manifest['triangular_mask'];matrix=manifest['matrix_mask']
missing={(i,j) for j in range(11) for i in range(j) if holes>>(j*(j-1)//2+i)&1}
assert sum(1<<(11*i+j) for i,j in missing)==matrix
blue={(i,j) for j in range(11) for i in range(j) if (i,j) not in missing}
assert len(blue)==41
seen={0}
while True:
    larger=seen|{a for e in blue if seen.intersection(e) for a in e}
    if seen==larger:break
    seen=larger
assert len(seen)==11
with tempfile.TemporaryDirectory() as scratch:
    out=Path(scratch)
    required={f'{t}/{n:02}.g6' for n in range(22)}|{f'{t}/{n:02}.proof' for n in range(21)}
    for bundle in manifest['archives']:
        file=w/bundle['file'];assert hashlib.sha256(file.read_bytes()).hexdigest()==bundle['sha256']
        with zipfile.ZipFile(file) as zipped:
            for member in zipped.namelist():
                assert member in required;required.remove(member)
                path=out/member;path.parent.mkdir(exist_ok=True)
                path.write_bytes(zipped.read(member))
    assert not required
    binary=out/'verify';subprocess.run(['c++','-O3','-std=c++17',w/'replay.cpp','-o',binary],check=True)
    rows=subprocess.check_output([binary,t],cwd=out,text=True).splitlines()
    assert len(rows)==21
    for n,row in enumerate(rows):
        value=row.split();assert value[:2]==[t,str(n)] and value[2::2]==['parents','toNext','blue']
        assert [int(i) for i in value[3::2]]==manifest['levels'][n]
    print(json.dumps({'target':t,'matrix':matrix,'edges':len(blue),'levels':len(rows),
                      'parents':sum(s[0] for s in manifest['levels']),
                      'isomorphisms':sum(s[1] for s in manifest['levels']),
                      'blue_placements':sum(s[2] for s in manifest['levels']),
                      'last_level':manifest['levels'][-1]},indent=2))
