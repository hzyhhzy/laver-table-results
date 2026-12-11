"""Rebuild the third-order theorem from repository sources, one module at a time."""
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
FINAL = {"Z3.LT.standard_meaning", "Z3.firstRow_unprovable"}


def modules():
    """Follow only local and shared finite-table imports. Std comes from Lean."""
    plan = {}

    def visit(name):
        if name in plan or name == "Std":
            return
        rel = Path(*name.split(".")).with_suffix(".lean")
        root = TABLES if name.startswith("LaverLowerBounds.") else HERE
        source = (root / rel).read_text(encoding="utf-8")
        for dep in IMPORT.findall(source):
            visit(dep)
        plan[name] = root, rel

    visit("Unprovable")
    return plan


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-bin", type=Path, help="directory with lean and leanchecker")
    parser.add_argument("--replay", action="store_true", help="also replay the full environment")
    args = parser.parse_args()
    suffix = ".exe" if os.name == "nt" else ""
    if args.lean_bin:
        bindir = args.lean_bin.resolve()
    else:
        if not shutil.which("lean"):
            parser.error("install Elan or provide --lean-bin")
        prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=HERE, text=True)
        bindir = Path(prefix.strip()) / "bin"
    lean = bindir / ("lean" + suffix)
    version = subprocess.check_output([lean, "--version"], cwd=HERE, text=True)
    if f"version {VERSION}," not in version:
        parser.error(f"expected Lean {VERSION}, got {version.strip()}")
    print(version.strip(), flush=True)
    work = HERE / ".build"
    work.mkdir(exist_ok=True)
    plan = modules()
    checked = set()
    with tempfile.TemporaryDirectory(dir=work) as out:
        env = dict(os.environ, LEAN_PATH=out, LEAN_NUM_THREADS="1")
        for index, (name, (root, rel)) in enumerate(plan.items(), 1):
            print(f"[{index}/{len(plan)}] {name}", flush=True)
            obj = (Path(out) / rel).with_suffix(".olean")
            obj.parent.mkdir(exist_ok=True, parents=True)
            res = subprocess.run(
                [lean, "-j1", "-M2400", "-T2400000", "-o", obj, rel],
                env=env, cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                text=True, encoding="utf-8", timeout=240)
            if res.returncode:
                raise SystemExit(res.stdout)
            if res.stdout:
                print(res.stdout.rstrip(), flush=True)
            if "sorry" in res.stdout:
                raise SystemExit("placeholder in proof")
            for theorem, axioms in re.findall(
                    r"'([^']+)' depends on axioms: \[([^\]]*)\]", res.stdout):
                if theorem in FINAL:
                    if not set(axioms.split(", ")) <= AXIOMS:
                        raise SystemExit(f"unexpected axiom in {theorem}")
                    checked.add(theorem)
        if checked != FINAL:
            raise SystemExit(f"missing axiom reports: {FINAL - checked}")
        if args.replay:
            subprocess.run([bindir / ("leanchecker" + suffix), "-v", "--fresh", "Unprovable"],
                           env=env, cwd=HERE, check=True, timeout=900)
    print("Verified the meaning and unprovability of the first-row sentence.")


if __name__ == "__main__":
    main()
