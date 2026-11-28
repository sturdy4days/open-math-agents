"""Replay the certificates in a fresh directory with Lean 4.33.1 on PATH."""
from pathlib import Path
import os
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
previous = here.parent / 'MandatoryPrimes'
quinary = here.parent / 'NineQuinary'
prior_modules = 'RawCaps Caps RareChecks GridBasics PriceEdges CostBudget'.split()
quinary_modules = (
    'ForestCancellation GridFiveRows GridFiveMixed GridFiveTail GridFiveTotal '
    'KernelLedger KernelForest KernelBad KernelGood KernelRatio SmallGains '
    'KernelSmall KernelLarge EmptyCore ShapeCore UnitaryCore'
).split()
modules = (
    'GridPrimeTail GridSevenRows GridSevenTotal PrimeCoreLedger PrimeCoreForest PrimeCoreTerminals '
    'PrimeCoreRatio PrimeCoreExclusion PrimeCoreRegistered PrimeCoreRange AuditPrime PrimeUnitary PrimeUnitaryRange'
).split()
with tempfile.TemporaryDirectory(prefix='core-two-five-') as path:
    folder = Path(path)
    original = os.environ.get('LEAN_PATH', '')
    env = {**os.environ, 'LEAN_PATH': os.pathsep.join([path, original])}
    for directory, names in [(previous, prior_modules), (quinary, quinary_modules), (here, modules)]:
        for name in names:
            source = name + '.lean'
            shutil.copy2(directory / source, folder / source)
            subprocess.run(['lean', '-j1', '-DElab.async=false', '-o', name + '.olean',
                            source], cwd=folder, env=env, check=True)
