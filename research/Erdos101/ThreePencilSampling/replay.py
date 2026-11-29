"""Replay all six modules against the pinned Mathlib checkout and check their axioms."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


REVISION = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN_VERSION = "4.33.1"
MODULES = ['EntryRows', 'TupleCount', 'PlaneSampling', 'SingularCount', 'VeroneseSampling', 'CurveConverse']
ENDPOINTS = [
    'CurveSampling.extensions',
    'CurveSampling.best_zero_set',
    'OMA.TupleCount.bad_tuple_count',
    'PlaneSampling.finrank',
    'PlaneSampling.row_apply',
    'PlaneSampling.polynomial_of_row',
    'PlaneSampling.row_of_polynomial',
    'CurveSampling.singular_upper',
    'CurveSampling.singular_if_zero',
    'CurveSampling.singular_lower',
    'CurveSampling.singular_sandwich',
    'CurveSampling.plane_sandwich',
    'CurveSampling.plane_fraction',
    'CurveSampling.plane_lower',
    'CurveSampling.singular_density_of_curve',
]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def git_revision(path):
    return subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()


def mathlib_libraries(mathlib, packages, build_lib):
    if git_revision(mathlib) != REVISION:
        raise SystemExit("Mathlib checkout differs from the revision in README.md")
    catalog = json.loads((mathlib / "lake-manifest.json").read_text())
    libraries = [build_lib or mathlib / ".lake/build/lib/lean"]
    if not (libraries[0] / "Mathlib.olean").is_file():
        raise SystemExit("Compiled Mathlib missing. Run 'lake exe cache get' in its checkout.")
    for entry in catalog["packages"]:
        package = packages / entry["name"]
        if git_revision(package) != entry["rev"]:
            raise SystemExit(f"Dependency {entry['name']} differs from its pinned revision")
        library = package / ".lake/build/lib/lean"
        if library.is_dir():
            libraries.append(library)
    return libraries


def checked_lean(lean, directory, env, args):
    result = subprocess.run([lean, "-j1", "-DElab.async=false", "-DwarningAsError=true", *args],
                            cwd=directory, env=env, capture_output=True, text=True)
    output = result.stdout + result.stderr
    if result.returncode:
        raise SystemExit(output or f"Lean failed on {args[-1]}")
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib", type=Path, help="pinned Mathlib git checkout with its cache")
    parser.add_argument("--packages-dir", type=Path, help="directory of Mathlib dependencies")
    parser.add_argument("--build-lib", type=Path, help="alternate compiled Mathlib directory")
    parser.add_argument("--lean", default="lean", help="Lean 4.33.1 executable")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    mathlib = args.mathlib.resolve()
    packages = (args.packages_dir or mathlib / ".lake/packages").resolve()
    libraries = mathlib_libraries(mathlib, packages, args.build_lib.resolve() if args.build_lib else None)
    executable = shutil.which(args.lean)
    if not executable:
        raise SystemExit("Lean executable missing")
    lean = str(Path(executable).absolute())
    version = subprocess.check_output([lean, "--version"], cwd=root, text=True)
    if not re.search(r"version " + re.escape(LEAN_VERSION) + r"[,)]", version):
        raise SystemExit(f"Expected Lean {LEAN_VERSION}, found {version.strip()}")

    with tempfile.TemporaryDirectory(prefix="curve-sampling-") as fresh:
        work = Path(fresh)
        shutil.copy(root / "lean-toolchain", work)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [work, *libraries])))
        for module in MODULES:
            filename = module + ".lean"
            shutil.copy(root / "src" / filename, work)
            checked_lean(lean, work, env, ["-o", module + ".olean", filename])
            print(f"Kernel checked {module}", flush=True)

        audit = ["import CurveConverse", *("#print axioms " + name for name in ENDPOINTS)]
        (work / "Audit.lean").write_text("\n".join(audit) + "\n")
        output = checked_lean(lean, work, env, ["Audit.lean"])
        results = {}
        for name, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output):
            results[name] = {word.strip() for word in axioms.split(",") if word.strip()}
        for name in re.findall(r"'([^']+)' does not depend on any axioms", output):
            results[name] = set()
        if set(results) != set(ENDPOINTS):
            raise SystemExit("Incomplete axiom audit:\n" + output)
        if any(axioms - ALLOWED for axioms in results.values()):
            raise SystemExit("Unexpected axioms:\n" + output)
        print(output.strip())
        print(f"Passed: {len(MODULES)} fresh modules, {len(results)} public theorems.")


if __name__ == "__main__":
    main()
