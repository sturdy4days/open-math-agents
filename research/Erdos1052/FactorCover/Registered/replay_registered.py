"""Replay the factor cover and original registered ancestors under the pinned lake environment."""
import argparse
import csv
from hashlib import sha1, sha256
import io
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
UPSTREAM = 'c7ffad9b7e5d5341b55813cfb3b6d16b163fcf41'
ARCHIVE_HASH = '89b585701c7ae4be49120ac40d88b75872da02d34f52720f9291a218358a90d3'
ADAPTERS = ('RegisteredSplit', 'RegisteredAudit', 'RegisteredCovered')

def replay(archive, upstream, check_inputs):
    assert sha256(archive.read_bytes()).hexdigest() == ARCHIVE_HASH
    with tempfile.TemporaryDirectory(prefix='registered-e11-') as folder:
        root = Path(folder)
        modules = []
        with ZipFile(archive) as zipped:
            table = io.StringIO(zipped.read('FactorCover/source-manifest.tsv').decode())
            for row in csv.DictReader(table, delimiter='\t'):
                name = row['module_path']
                if row['scope'] != 'cover' and name not in ('BoundComposition.lean', 'CoveredSplit.lean'):
                    continue
                src = zipped.read('FactorCover/src/' + name)
                assert sha256(src).hexdigest() == row['sha256']
                dest = root / name
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(src)
                modules.append(name)
        refs = (HERE / 'upstream-sources.tsv').read_text()
        for row in csv.DictReader(io.StringIO(refs), delimiter='\t'):
            src = subprocess.check_output(['git', '-C', upstream, 'show', f"{UPSTREAM}:{row['path']}"])
            assert sha256(src).hexdigest() == row['sha256']
            obj_hash = sha1(f'blob {len(src)}\0'.encode() + src).hexdigest()
            assert obj_hash == row['git_blob']
            name = row['module'] + '.lean'
            (root / name).write_bytes(src)
            modules.append(name)
        for module in ADAPTERS:
            name = module + '.lean'
            shutil.copy2(HERE / name, root / name)
            modules.append(name)
        if check_inputs:
            print('Verified the pinned factor archive and the three full upstream source blobs.')
            return
        lean = shutil.which('lean')
        version = subprocess.check_output([lean, '--version'], text=True)
        assert 'version 4.33.1' in version, version
        deps = [str(Path(x).resolve()) for x in os.environ['LEAN_PATH'].split(os.pathsep) if x]
        env = {**os.environ, 'LEAN_PATH': os.pathsep.join([str(root), *deps])}
        for name in modules:
            print('Checking', name, flush=True)
            subprocess.run([lean, '-j1', '-DElab.async=false', '-o', Path(name).with_suffix('.olean'), name],
                           cwd=root, env=env, check=True)

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('factor_cover_zip', type=Path)
    parser.add_argument('upstream_checkout', type=Path)
    parser.add_argument('--check-inputs', action='store_true')
    args = parser.parse_args()
    replay(args.factor_cover_zip.resolve(), args.upstream_checkout.resolve(), args.check_inputs)
