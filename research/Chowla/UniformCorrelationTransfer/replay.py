"""Replay the correlation transfer modules against the pinned Mathlib checkout and check their axioms."""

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
def declarations(directory):
    """Get public theorem names and topologically order the packet's imports."""
    sources = {p.stem: p.read_text() for p in sorted(directory.glob("*.lean"))}
    modules, endpoints = [], []
    dependencies = {}
    for module, source in sources.items():
        imported = re.findall(r"^import ([\w.]+)$", source, re.M)
        external = [name for name in imported if name != "Mathlib" and
                    not name.startswith("Mathlib.") and name not in sources]
        if external:
            raise SystemExit(f"{module} is missing an import: {external}")
        dependencies[module] = {name for name in imported if name in sources}
        namespace, = re.findall(r"^namespace ([\w.]+)$", source, re.M)
        names = re.findall(r"^(?:protected )?(?:theorem|lemma) ([\w']+)", source, re.M)
        endpoints.extend(namespace + "." + name for name in names)
    while len(modules) < len(sources):
        ready = sorted(name for name, deps in dependencies.items()
                       if name not in modules and deps.issubset(modules))
        if not ready:
            raise SystemExit("Packet sources contain a cyclic import")
        modules.extend(ready)
    if not modules or not endpoints:
        raise SystemExit("No research theorems found")
    return modules, endpoints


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
    modules, endpoints = declarations(root / "src")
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

    with tempfile.TemporaryDirectory(prefix="correlation-transfer-") as fresh:
        work = Path(fresh)
        shutil.copy(root / "lean-toolchain", work)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [work, *libraries])))
        for module in modules:
            filename = module + ".lean"
            shutil.copy(root / "src" / filename, work)
            checked_lean(lean, work, env, ["-o", module + ".olean", filename])
            print(f"Kernel checked {module}", flush=True)

        audit = [*("import " + module for module in modules),
                 *("#print axioms " + name for name in endpoints)]
        (work / "Audit.lean").write_text("\n".join(audit) + "\n")
        output = checked_lean(lean, work, env, ["Audit.lean"])
        results = {}
        for name, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output):
            results[name] = {word.strip() for word in axioms.split(",") if word.strip()}
        for name in re.findall(r"'([^']+)' does not depend on any axioms", output):
            results[name] = set()
        if set(results) != set(endpoints):
            raise SystemExit("Incomplete axiom audit:\n" + output)
        if any(axioms - ALLOWED for axioms in results.values()):
            raise SystemExit("Unexpected axioms:\n" + output)
        print(output.strip())
        print(f"Passed: {len(modules)} fresh modules, {len(results)} public theorems.")


if __name__ == "__main__":
    main()
