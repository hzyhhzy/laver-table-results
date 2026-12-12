"""Check finite-order unprovability, one module and one Lean worker at a time."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
TABLES = HERE.parents[1] / "laver_table_lower_bounds" / "lean"
VERSION = (HERE / "lean-toolchain").read_text().strip().split(":v")[-1]
IMPORT = re.compile(r"^import ([\w.]+)$", re.M)
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TARGET = "Main"
FINAL = {
    "LaverConstruction.exists_table",
    "ZOmega.LT.standard_meaning",
    "ZOmega.firstRow_unprovable",
    "ZOmega.countermodel",
    "ZOmega.common_period_model",
    "ZOmega.ordinary",
    "ZOmega.unbounded_iff",
    "ZOmega.LT.least",
    "ZOmega.LT.common_iff",
    "ZOmega.LT.nonstandard",
    "ZOmega.Model.fullComprehension",
    "ZOmega.Model.fullInduction",
    "ZOmega.soundPlus",
    "ZOmega.viaModel",
    "ZOmega.firstRow_unprovable_with_truePiOne",
}


def modules(targets, shared):
    plan = {}

    def visit(name):
        if name in plan or name == "Std":
            return
        if not re.fullmatch(r"\w+(?:\.\w+)*", name):
            raise ValueError(name)
        rel = Path(*name.split(".")).with_suffix(".lean")
        root = shared if name.startswith("LaverLowerBounds.") else HERE
        source = (root / rel).read_text(encoding="utf-8")
        deps = [dep for dep in IMPORT.findall(source) if dep != "Std"]
        for dep in deps:
            visit(dep)
        plan[name] = root, rel, deps

    for target in targets:
        visit(target)
    return plan


def check(args, out):
    suffix = ".exe" if os.name == "nt" else ""
    if args.lean_bin:
        bindir = args.lean_bin.resolve()
    else:
        if not shutil.which("lean"):
            raise SystemExit("install Elan or provide --lean-bin")
        prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=HERE, text=True)
        bindir = Path(prefix.strip()) / "bin"
    lean = bindir / ("lean" + suffix)
    version = subprocess.check_output([lean, "--version"], cwd=HERE, text=True)
    if f"version {VERSION}," not in version:
        raise SystemExit(f"expected Lean {VERSION}, got {version.strip()}")
    if not args.dev:
        print(version.strip(), flush=True)
    checked = set()
    plan = modules(args.modules or [TARGET], args.tables.resolve())
    env = dict(os.environ, LEAN_PATH=str(out), LEAN_NUM_THREADS="1")
    built = {}
    for index, (name, (root, rel, deps)) in enumerate(plan.items(), 1):
        obj = (out / rel).with_suffix(".olean")
        obj.parent.mkdir(exist_ok=True, parents=True)
        modified = max([(root / rel).stat().st_mtime_ns] +
                       [built[dep] for dep in deps])
        if (args.dev and name not in args.modules and obj.exists()
                and obj.stat().st_mtime_ns > modified):
            built[name] = obj.stat().st_mtime_ns
            continue
        print(f"[{index}/{len(plan)}] {name}", flush=True)
        res = subprocess.run(
            [lean, "-j1", "-M1800", "-T2400000", "-o", obj, rel],
            env=env, cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            text=True, encoding="utf-8", timeout=240)
        if res.stdout:
            print(res.stdout.rstrip(), flush=True)
        if res.returncode:
            raise SystemExit(res.returncode)
        if "sorry" in res.stdout or "declaration uses 'admit'" in res.stdout:
            raise SystemExit("placeholder in proof")
        for theorem, axioms in re.findall(
                r"'([^']+)' depends on axioms: \[([^\]]*)\]", res.stdout):
            if not set(axioms.split(", ")) <= AXIOMS:
                raise SystemExit(f"unexpected axiom in {theorem}")
            checked.add(theorem)
        built[name] = obj.stat().st_mtime_ns
    if not args.dev and TARGET in plan and not FINAL <= checked:
        raise SystemExit(f"missing axiom reports: {FINAL - checked}")
    if args.replay:
        for target in args.modules or [TARGET]:
            subprocess.run([bindir / ("leanchecker" + suffix), "-v", "--fresh", target],
                           env=env, cwd=HERE, check=True, timeout=900)
    if not args.dev:
        print("Verified " + ", ".join(args.modules or [TARGET]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-bin", type=Path, help="folder with lean and leanchecker")
    parser.add_argument("--tables", type=Path, default=TABLES, help="parent of LaverLowerBounds/")
    parser.add_argument("--replay", action="store_true", help="recheck the targets from an empty environment")
    parser.add_argument("--dev", action="store_true", help="incremental development only")
    parser.add_argument("modules", nargs="*")
    args = parser.parse_args()
    if args.dev and args.replay:
        parser.error("use a fresh build for replay")
    work = HERE / ".build"
    work.mkdir(exist_ok=True)
    if args.dev:
        check(args, work)
    else:
        with tempfile.TemporaryDirectory(dir=work) as out:
            check(args, Path(out))


if __name__ == "__main__":
    main()
