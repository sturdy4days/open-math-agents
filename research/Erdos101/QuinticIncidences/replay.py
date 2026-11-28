"""Run in the pinned FormalConjectures Lean environment, e.g. lake env python3 replay.py."""
from graphlib import TopologicalSorter
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import json
import os
import re
import subprocess

root = Path(__file__).resolve().parent
manifest = json.loads((root / 'sources.json').read_text())
sources = {p.stem: p for p in root.glob('*.lean')}
assert set(sources) == set(manifest)
dependencies = {}
for name, path in sources.items():
    assert hashlib.sha256(path.read_bytes()).hexdigest() == manifest[name]
    imported = re.findall(r'^import (\S+)', path.read_text(), re.MULTILINE)
    dependencies[name] = set(imported).intersection(sources)

with TemporaryDirectory() as build:
    env = os.environ.copy()
    env['LEAN_PATH'] = build + os.pathsep + env.get('LEAN_PATH', '')
    for name in TopologicalSorter(dependencies).static_order():
        command = [env.get('LEAN', 'lean'), '-j1', '-M10000', '-DElab.async=false',
                   '-o', str(Path(build) / (name + '.olean')), sources[name].name]
        run = subprocess.run(command, cwd=root, env=env, capture_output=True, text=True)
        diagnostic = run.stdout + run.stderr
        print(name, flush=True)
        print(diagnostic, end='', flush=True)
        if run.returncode or 'sorryAx' in diagnostic:
            raise SystemExit(run.returncode or 1)
        for group in re.findall(r'depends on axioms: \[(.*?)\]', diagnostic, re.DOTALL):
            if set(group.split(', ')) - {'propext', 'Classical.choice', 'Quot.sound'}:
                raise SystemExit('Unexpected proof axiom for ' + name)
print('Verified', len(sources), 'source modules.', flush=True)
