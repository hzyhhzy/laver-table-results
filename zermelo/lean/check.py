"""Rebuild the Zermelo proof from source, optionally replaying it in the Lean kernel."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
SOURCES = (HERE, REPO / "finite-order" / "lean", REPO / "laver_table_lower_bounds" / "lean")
VERSION = (HERE / "lean-toolchain").read_text().strip().split(":v")[-1]
TARGET = "ZConclusion"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = {"Zerm." + t for t in (
    "Z_not_proves", "Z_truePiOne_not_proves", "standard_periods", "countermodel", "full_witness"
)}


def modules():
    plan = {}

    def visit(name):
        if name in plan or name in {"Init", "Std"}:
            return
        rel = Path(*name.split(".")).with_suffix(".lean")
        roots = [directory for directory in SOURCES if (directory / rel).is_file()]
        if len(roots) != 1:
            raise ValueError(f"expected one source for {name}, found {roots}")
        root = roots[0]
        text = (root / rel).read_text(encoding="utf-8")
        for dep in re.findall(r"^import ([\w.]+)$", text, re.M):
            visit(dep)
        plan[name] = root, rel

    visit(TARGET)
    return plan


def verify(bindir, replay, out):
    suffix = ".exe" if os.name == "nt" else ""
    lean = bindir / ("lean" + suffix)
    version = subprocess.check_output([lean, "--version"], cwd=HERE, text=True)
    if f"version {VERSION}," not in version:
        raise SystemExit(f"expected Lean {VERSION}, got {version.strip()}")
    print(version.strip(), flush=True)
    plan = modules()
    env = dict(os.environ, LEAN_PATH=str(out), LEAN_NUM_THREADS="1")
    checked = set()
    for index, (name, (root, rel)) in enumerate(plan.items(), 1):
        obj = (out / rel).with_suffix(".olean")
        obj.parent.mkdir(exist_ok=True, parents=True)
        print(f"[{index}/{len(plan)}] {name}", flush=True)
        result = subprocess.run(
            [lean, "-j1", "-M2200", "-T3600000", "-o", obj, rel], cwd=root, env=env,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            text=True, encoding="utf-8", timeout=240)
        if result.stdout:
            print(result.stdout.rstrip(), flush=True)
        if result.returncode:
            raise SystemExit(result.returncode)
        if "sorry" in result.stdout or "declaration uses 'admit'" in result.stdout:
            raise SystemExit("placeholder in proof")
        for theorem, axioms in re.findall(
                r"'([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout):
            if not set(axioms.split(", ")) <= AXIOMS:
                raise SystemExit(f"unexpected axiom in {theorem}")
            if name == TARGET:
                checked.add(theorem)
    if not EXPECTED <= checked:
        raise SystemExit(f"missing axiom reports: {EXPECTED - checked}")
    if replay:
        print(f"leanchecker --fresh {TARGET}", flush=True)
        subprocess.run([bindir / ("leanchecker" + suffix), "--fresh", TARGET],
                       cwd=HERE, env=env, check=True, timeout=900)
    print(f"Verified {TARGET} ({len(plan)} modules)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-bin", type=Path, help="directory containing lean and leanchecker")
    parser.add_argument("--replay", action="store_true", help="also run leanchecker --fresh")
    args = parser.parse_args()
    if args.lean_bin:
        bindir = args.lean_bin.resolve()
    else:
        if not shutil.which("lean"):
            raise SystemExit("install Elan or provide --lean-bin")
        prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=HERE, text=True)
        bindir = Path(prefix.strip()) / "bin"
    work = HERE / ".build"
    work.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work) as out:
        verify(bindir, args.replay, Path(out))


if __name__ == "__main__":
    main()
