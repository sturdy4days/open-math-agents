#!/usr/bin/env python3
"""Replay the registered-geometry packet with pinned Lean libraries."""
from argparse import ArgumentParser
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
COMPILER = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def checkout_at(path, revision):
    head = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
    if head != revision:
        raise ValueError(f"Unexpected revision of {path.name}: {head}")


def audit_output(output):
    flat = " ".join(output.split())
    pairs = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", flat)
    records = {name: [p.strip() for p in axioms.split(",") if p.strip()] for name, axioms in pairs}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", flat):
        records[name] = []
    for name, axioms in records.items():
        if set(axioms) - ALLOWED:
            raise ValueError(f"{name} uses unexpected axioms: {axioms}")
    return records


def run_lean(lean, cwd, env, source, obj):
    cmd = [lean, "-j1", "-M8500", "-DElab.async=false", "-o", str(obj), str(source)]
    result = subprocess.run(cmd, cwd=cwd, env=env, text=True, capture_output=True)
    output = result.stdout + result.stderr
    if result.returncode:
        raise RuntimeError(f"{source} failed\n{output}")
    return output


def check_samples():
    examples = ROOT / "examples"
    generator = str(examples / "sparse_pencils.py")
    reference = json.loads((examples / "sample-verified.json").read_text())
    with TemporaryDirectory(prefix="pencil-coordinates-") as temp:
        generated = Path(temp) / "sample.json"
        printed = subprocess.check_output([sys.executable, generator, "--degree", "2", "--size", "7",
                                          "--write-points", str(generated)], text=True)
        replay = subprocess.check_output([sys.executable, generator, "--check-points",
                                         str(examples / "sample.json")], text=True)
        if json.loads(printed) != reference or json.loads(replay) != reference:
            raise ValueError("The finite incidence census changed")
        if json.loads(generated.read_text()) != json.loads((examples/"sample.json").read_text()):
            raise ValueError("The regenerated sample coordinates changed")
    return reference


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--project", required=True, type=Path, help="Pinned Formal Conjectures checkout")
    parser.add_argument("--mathlib-lib", type=Path, help="Optional relocated compiled mathlib library")
    parser.add_argument("--formal-lib", type=Path, help="Optional relocated compiled FormalConjecturesUtil library")
    parser.add_argument("--lean", default="lean", help="Pinned lean executable")
    parser.add_argument("--jobs", type=int, default=1, help="Maximum simultaneously checked modules")
    parser.add_argument("--report", type=Path, help="Destination for the replay report")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    root = args.project.resolve()
    packages = root / ".lake/packages"
    mathlib = packages / "mathlib"
    checkout_at(root, FC)
    checkout_at(mathlib, MATHLIB)
    compiler = subprocess.check_output([args.lean, "--version"], text=True).strip()
    if "version 4.33.1," not in compiler or COMPILER not in compiler:
        raise ValueError(f"Unexpected compiler: {compiler}")
    mathlib_lib = (args.mathlib_lib or mathlib / ".lake/build/lib/lean").resolve()
    formal_lib = (args.formal_lib or root / ".lake/build/lib/lean").resolve()
    if not (mathlib_lib/"Mathlib.olean").is_file() or not (formal_lib/"FormalConjecturesUtil.olean").is_file():
        raise ValueError("Build the pinned mathlib and FormalConjecturesUtil libraries first")
    libraries = [mathlib_lib, formal_lib]
    for dep in json.loads((mathlib/"lake-manifest.json").read_text())["packages"]:
        dep_dir = packages / dep["name"]
        checkout_at(dep_dir, dep["rev"])
        libraries.append(dep_dir/".lake/build/lib/lean")

    manifest = json.loads((ROOT/"modules.json").read_text())
    modules = manifest["modules"]
    for name, spec in modules.items():
        data = (ROOT/"src"/spec["file"]).read_bytes()
        if sha256(data).hexdigest() != spec["sha256"]:
            raise ValueError(f"Source bytes do not match the manifest for {name}")
    sample = check_samples()
    reports = {}
    alerts = {}
    with TemporaryDirectory(prefix="pencil-lean-") as temp:
        build = Path(temp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[build,*libraries])))
        def compile_one(name):
            source = Path(modules[name]["file"])
            obj = build / source.with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            out = run_lean(args.lean, ROOT/"src", env, source, obj)
            result = audit_output(out)
            commands = re.findall(r"^#print axioms\b", (ROOT/"src"/source).read_text(), re.M)
            if len(result) != len(commands):
                raise ValueError(f"Missing embedded axiom report for {name}")
            warnings = [line for line in out.splitlines() if "warning:" in line]
            return result, warnings

        pending, finished, active = set(modules), set(), {}
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            while pending or active:
                ready = sorted(name for name in pending if
                               set(modules[name]["imports"]).intersection(modules).issubset(finished))
                for name in ready[:args.jobs-len(active)]:
                    pending.remove(name)
                    active[pool.submit(compile_one, name)] = name
                if not active:
                    raise RuntimeError("Unresolvable dependency cycle")
                done, _ = wait(active, return_when=FIRST_COMPLETED)
                for task in done:
                    name = active.pop(task)
                    result, warnings = task.result()
                    finished.add(name)
                    reports.update(result)
                    if warnings:
                        alerts[name] = warnings
                    print("Checked", name, flush=True)

        audit = build / "PacketAudit.lean"
        full_imports = [f"import {name}" for name in sorted(modules)]
        guards = [f"#print axioms {name}" for name in manifest["endpoints"]]
        audit.write_text("\n".join(full_imports + ["", "/-! Audit packet endpoints. -/", ""] + guards) + "\n")
        out = run_lean(args.lean, build, env, audit.name, build/"PacketAudit.olean")
        endpoints = audit_output(out)
        if set(endpoints) != set(manifest["endpoints"]):
            raise RuntimeError("Incomplete protected endpoint audit")
    report = {"lean":compiler,"formal_conjectures":FC,"mathlib":MATHLIB,
              "compiled_modules":sorted(modules),"source_hashes":{k:s["sha256"] for k,s in sorted(modules.items())},
              "embedded_axioms":dict(sorted(reports.items())),
              "endpoint_axioms":dict(sorted(endpoints.items())),
              "compiler_warnings":alerts,"sample":sample}
    print(f"Checked {len(modules)} modules and {len(endpoints)} protected endpoints.", flush=True)
    if args.report:
        args.report.write_text(json.dumps(report, indent=2)+"\n")


if __name__ == "__main__":
    main()
