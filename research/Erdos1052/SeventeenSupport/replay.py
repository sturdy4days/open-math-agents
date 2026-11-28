"""Replay the certificates in a fresh directory with Lean 4.33.1 on PATH."""
from pathlib import Path
import os
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
previous = here.parent / 'MandatoryPrimes'
atlas = here.parent / 'OnlySeventeen'
second = here.parent / 'SecondPrime'
quinary = here.parent / 'NineQuinary'
prior_modules = 'RawCaps Caps RareChecks GridBasics PriceEdges CostBudget'.split()
quinary_modules = (
    'ForestCancellation GridFiveRows GridFiveMixed GridFiveTail GridFiveTotal '
    'KernelLedger KernelForest KernelBad KernelGood KernelRatio SmallGains '
    'KernelSmall KernelLarge EmptyCore ShapeCore UnitaryCore'
).split()
second_modules = (
    'GridPrimeTail GridSevenRows GridSevenTotal PrimeCoreLedger PrimeCoreForest PrimeCoreTerminals '
    'PrimeCoreRatio PrimeCoreExclusion PrimeCoreRegistered PrimeCoreRange AuditPrime PrimeUnitary PrimeUnitaryRange'
).split()
atlas_modules = (
    'SeedBad SmallPrimeCases SeventeenResidues SeventeenExponent AtlasCells AtlasProduct AtlasCheck '
    'AtlasBlock00 AtlasBlock01 AtlasBlock02 AtlasBlock03 AtlasBlock04 AtlasBlock05 AtlasBlock06 '
    'AtlasBlock07 AtlasComplete AtlasExclusion SeventeenEleven SeventeenForced AtlasRegistered '
    'AuditAtlas UnitaryKernelSupport AtlasUnitary'
).split()
support_modules = ['SeventeenFirstExponent', 'SeventeenDivisors', 'FeeTable', 'FeePredicates', 'FeeBlock00', 'FeeBlock01', 'FeeBlock02', 'FeeBlock03', 'FeeBlock04', 'FeeBlock05', 'FeeBlock06', 'FeeBlock07', 'FeeBlock08', 'FeeBlock09', 'FeeBlock10', 'FeeBlock11', 'FeeChecks', 'FeeEdges', 'FeeSupport', 'FeeWallet', 'FeeProduct', 'FeeForcing', 'ChainRegistered', 'UnitChainConclusions']
with tempfile.TemporaryDirectory(prefix='core-two-five-') as path:
    folder = Path(path)
    original = os.environ.get('LEAN_PATH', '')
    env = {**os.environ, 'LEAN_PATH': os.pathsep.join([path, original])}
    for directory, names in [(previous, prior_modules), (quinary, quinary_modules), (second, second_modules), (atlas, atlas_modules), (here, support_modules)]:
        for name in names:
            source = name + '.lean'
            shutil.copy2(directory / source, folder / source)
            subprocess.run(['lean', '-j1', '-DElab.async=false', '-o', name + '.olean',
                            source], cwd=folder, env=env, check=True)
