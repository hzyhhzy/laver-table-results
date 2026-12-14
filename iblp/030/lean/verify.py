"""Compile the well-order and successor proofs, audit axioms and replay both.

Usage: python verify.py [path/to/lean]
The Lean installation must have a matching leanchecker in the same directory.
No network or project imports are needed.
"""
from pathlib import Path
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile

BASE = Path(__file__).resolve().parent
MAIN_CHECKS = """
at030 sound030 acc030 wf030 admissible030 starTrace030 noFallback030
reachable030 order030 initial030 initialFS030 fallbackInvariant initialWellOrder030
strictlyBelow030 wellOrderWords030 fs030 variants030 iblp030 iblp030_strict
leastStandard030 noInfiniteDescending030 finiteTermination030
""".split()
MODULES = [
    ("IBLP030", "Std", MAIN_CHECKS),
    ("Successor", "IBLP030", ["successor030"]),
]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def copy_source(out, module, dependency):
    file = module + ".lean"
    data = (BASE / file).read_bytes()
    text = data.decode("utf-8").replace("\r\n", "\n")
    imports = re.findall(r"^import\s+(.+)$", text, re.MULTILINE)
    if imports != [dependency]:
        sys.exit("Unexpected imports in " + file + " " + str(imports))
    prohibited = re.compile(r"\b(?:axiom|sorry|sorryAx|admit|native_decide|unsafe|run_tac|postulate)\b")
    match = prohibited.search(text)
    if match:
        sys.exit("Unexpected keyword in " + file + " " + match.group())
    print(file, str(len(text.splitlines())) + " lines")
    print("SHA256", hashlib.sha256(data).hexdigest())
    print("Imports", imports)
    (out / file).write_bytes(data)


def audit(log, checks):
    if "error:" in log or "warning:" in log:
        sys.exit("Diagnostics in Lean output.")
    found = re.findall(r"'IBLP\.WF030\.(\w+)' depends on axioms:\s*\[([^\]]*)\]", log)
    if sorted(name for name, _ in found) != sorted(checks):
        sys.exit("Unexpected axiom checks " + str([name for name, _ in found]))
    for decl, axioms in found:
        deps = {a.strip() for a in axioms.split(",") if a.strip()}
        if not deps <= ALLOWED:
            sys.exit("Unexpected dependency for " + decl + " " + str(deps - ALLOWED))
    print("Axiom checks passed", len(found))


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    path = shutil.which(sys.argv[1] if len(sys.argv) > 1 else "lean")
    if not path:
        sys.exit("Pass the location of the Lean 4.33.1 executable as the only argument.")
    lean = Path(path).absolute()
    checker = lean.with_name("leanchecker" + lean.suffix)
    if not checker.is_file():
        sys.exit("Matching leanchecker executable not found.")
    with tempfile.TemporaryDirectory(prefix="iblp030-") as name:
        out = Path(name)
        for module, dependency, _ in MODULES:
            copy_source(out, module, dependency)
        # Pin elan if the provided command happens to be its shim.
        (out / "lean-toolchain").write_text("leanprover/lean4:v4.33.1\n", encoding="ascii")
        env = os.environ.copy()
        env.update(LEAN_PATH=name, LEAN_NUM_THREADS="1", OMP_NUM_THREADS="1",
                   OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1")
        env["PATH"] = str(lean.parent) + os.pathsep + env.get("PATH", "")

        def invoke(exe, *args):
            print("\n>", exe.name, *args, flush=True)
            p = subprocess.run([str(exe), *args], cwd=out, env=env,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            result = p.stdout.decode("utf8", errors="replace")
            print(result, end="", flush=True)
            if p.returncode:
                sys.exit("Failed with status " + str(p.returncode))
            return result

        version = invoke(lean, "--version")
        if not re.search(r"version 4\.33\.1\b", version):
            print("Version differs from Lean 4.33.1 used for this proof.")
        for module, _, checks in MODULES:
            log = invoke(lean, "-j1", "-M4096", "-DwarningAsError=true",
                         "-o", module + ".olean", module + ".lean")
            audit(log, checks)
        # --fresh replays the requested module and all of its imports.
        invoke(checker, "--fresh", "--verbose", "Successor")
        print("Fresh kernel replay passed.")


if __name__ == "__main__":
    main()
