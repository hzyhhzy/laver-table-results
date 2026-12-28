"""Check the archived source closures or materialize one in a new Lake project.

This script uses only Python's standard library. It does not invoke Lean,
download dependencies, or change the adjacent release project.
"""
from __future__ import annotations

import argparse
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import re
import shutil

HERE = Path(__file__).resolve().parent
BASE = HERE.parent.parent / "lean"
REPO = BASE.parent.parent
CATALOG = json.loads((HERE / "catalog.json").read_text(encoding="utf-8"))
SNAPSHOTS = CATALOG["snapshots"]
IMPORT = re.compile(r"(?m)^[ \t]*(?:(?:public|meta)\s+)?import\s+([\w.]+)")
EXTERNAL = {"Lean", "Init", "Std", "Mathlib", "Batteries", "Lake", "Aesop",
            "Qq", "ProofWidgets", "ImportGraph"}
LATE_ENTRIES = {"JumpEnd", "TileBraid", "NormalizeFive"}


def filename(module: str) -> Path:
    if not re.fullmatch(r"\w+(?:\.\w+)*", module):
        raise ValueError(f"Invalid module name {module!r}")
    return Path(module.replace(".", "/") + ".lean")


@lru_cache(maxsize=None)
def source_info(file: Path) -> tuple[str, list[str]]:
    if REPO not in file.resolve().parents or file.suffix != ".lean":
        raise ValueError(f"Invalid source path {file}")
    text = file.read_text(encoding="utf-8-sig")
    return hashlib.sha256(text.encode("utf-8")).hexdigest(), IMPORT.findall(text)


def closure(name: str, choices: list[str] | None = None) -> dict[str, Path]:
    entry = SNAPSHOTS[name]
    aliases = {**CATALOG["default"], **entry["replace"]}
    files = {}
    visiting = set()

    def visit(m: str) -> None:
        if m in files or m.split(".")[0] in EXTERNAL:
            return
        if m in visiting:
            raise ValueError(f"Import cycle at {m}")
        visiting.add(m)
        path = REPO / aliases[m] if m in aliases else BASE / filename(m)
        for dep in source_info(path)[1]:
            visit(dep)
        files[m] = path
        visiting.remove(m)

    for root in choices or entry["roots"]:
        visit(root)
    if not choices:
        h = hashlib.sha256()
        for m, file in sorted(files.items()):
            h.update(f"{m} {source_info(file)[0]}\n".encode("utf-8"))
        if len(files) != entry["modules"] or h.hexdigest() != entry["sha256"]:
            raise ValueError(f"{name} has a different source closure or file contents")
    return files


def materialize(dest: Path, files: dict[str, Path], roots: list[str]) -> None:
    # Never overlay a project that may already contain other versions.
    dest.mkdir(parents=True, exist_ok=False)
    for module, file in files.items():
        target = dest / filename(module)
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(file, target)
    for name in ("lean-toolchain", "Q5Bounds/Foundation/LICENSE",
                 "Q5Bounds/Foundation/NOTICE"):
        (dest / name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(BASE / name, dest / name)

    package = "LaverBoundaryNotes"
    manifest = json.loads((BASE / "lake-manifest.json").read_text(encoding="utf-8"))
    manifest["name"] = package
    (dest / "lake-manifest.json").write_text(
        json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    header = (BASE / "lakefile.toml").read_text(encoding="utf-8").split("[[lean_lib]]")[0]
    header = re.sub(r"(?m)^name = .*$", f'name = "{package}"', header, count=1)
    header = re.sub(r"(?m)^defaultTargets = .*$", 'defaultTargets = ["Notebook"]', header)
    names = sorted({m.split(".")[0] for m in files} | {"Notebook"})
    libs = "\n".join(f'[[lean_lib]]\nname = "{m}"\n' for m in names)
    (dest / "lakefile.toml").write_text(header + libs, encoding="utf-8")
    (dest / "Notebook.lean").write_text(
        "".join(f"import {m}\n" for m in roots), encoding="utf-8")
    if LATE_ENTRIES.issubset(files):
        # The proof-dependency audit runs separately from the theorem imports.
        (dest / "localmodules.txt").write_text(
            "".join(f"{m}\n" for m in sorted(files)), encoding="utf-8")
        shutil.copyfile(HERE / "InspectLate.lean", dest / "InspectLate.lean")
    print(f"Copied {len(files)} source modules and the import file Notebook.lean to {dest}")


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("snapshot", nargs="?", choices=sorted(SNAPSHOTS))
    p.add_argument("--root", action="append", help="Limit the copy to this entry and its imports")
    p.add_argument("--dest", type=Path, help="Write the sources in a new directory")
    args = p.parse_args()
    if not args.snapshot and (args.root or args.dest):
        p.error("--root and --dest require a snapshot")
    for name in [args.snapshot] if args.snapshot else sorted(SNAPSHOTS):
        all_files = closure(name)
        print(f"{name}  {len(all_files)} local modules verified")
        if args.root:
            missing = set(args.root) - all_files.keys()
            if missing:
                p.error(f"Unknown modules {sorted(missing)}")
            subset = closure(name, args.root)
            print(f"  selected {len(subset)} modules for {', '.join(args.root)}")
        else:
            subset = all_files
        if args.dest:
            materialize(args.dest, subset, args.root or SNAPSHOTS[name]["roots"])


if __name__ == "__main__":
    main()
