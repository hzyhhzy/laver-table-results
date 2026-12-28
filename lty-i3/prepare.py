"""Install the pinned v30 sources from this checkout or the original full archive."""
from __future__ import annotations

import argparse
from hashlib import sha256
import os
import shutil
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
VENDOR = ROOT / ".vendor"
BUNDLED = ROOT / "inputs/v30"
SOURCE_LIST = "43a4c0abafb32c5788e1ae863e6f0b888cfd0d5103aaf37951bc84b0223a5f5d"
V30 = "cafebe82df48a5b4709823593e3b3022d671ad7c41d3b4716a9e1826698c1959"
TAR = "07328c60c3c8db74513307202e5aaffc0c3a1d4680549dff81d7660924456d7d"
MANIFEST = "81806f7facc4026d1bd80490f6f776fe3f1d8848d95307f826046b29e1f6b257"


def verify(filename: Path, digest: str) -> None:
    if sha256(filename.read_bytes()).hexdigest() != digest:
        raise ValueError(f"SHA256 mismatch for {filename}")


def generated(root: Path, normalize: bool) -> None:
    manifest = root / "dependencies.sha256"
    verify(manifest, MANIFEST)
    expected = {}
    for line in manifest.read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ")
        expected[root / name] = digest
    found = {*root.glob("LT/**/*.lean"), *root.glob("LTF/**/*.lean"), root / "F1PA/HuBase.lean"}
    if len(expected) != 101 or found != set(expected):
        raise RuntimeError("Wrong set of upstream source files")
    for file, digest in expected.items():
        data = file.read_bytes()
        if normalize and sha256(data).hexdigest() != digest:
            normalized = data.replace(b"\r\n", b"\n")
            if sha256(normalized).hexdigest() == digest:
                file.write_bytes(normalized)
        verify(file, digest)


def run(*argv: Path) -> None:
    subprocess.run([sys.executable, "-X", "utf8", *argv], check=True,
                   env={**os.environ, "PYTHONUTF8": "1"})


def selected(root: Path) -> list[str]:
    """Compare all 420 imported v30 modules and five support files, byte for byte."""
    manifest = BUNDLED / "sources.sha256"
    verify(manifest, SOURCE_LIST)
    names = []
    for line in manifest.read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ")
        verify(root / name, digest)
        names.append(name)
    if len(set(names)) != 425 or sum(m.endswith(".lean") for m in names) != 420:
        raise ValueError("Incomplete v30 metadata")
    return names


def prepare_selected(upstream: Path | None, out: Path) -> None:
    """Only install sources actually used in the comparison. No ZIP is needed."""
    if upstream is not None:
        verify(upstream, TAR)
    sources = selected(BUNDLED)
    out.mkdir(parents=True, exist_ok=True)
    target = out / "F1Segments"
    if target.exists():
        selected(target)
        generated(target, False)
        print(f"Verified existing {target}")
        return
    with TemporaryDirectory(dir=out, prefix="init-") as tmp:
        root = Path(tmp).resolve() / "F1Segments"
        for name in sources:
            dest = root / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(BUNDLED / name, dest)
        selected(root)
        run(root / "prepare.py", *([upstream.resolve()] if upstream else []))
        generated(root, True)
        selected(root)
        root.rename(target)
    print("Verified and installed the 420 imported v30 Lean modules")


def prepare(archive: Path, upstream: Path | None, out: Path) -> None:
    verify(archive, V30)
    if BUNDLED.is_dir():
        names = selected(BUNDLED)
        with ZipFile(archive) as z:
            for name in names:
                if z.read("F1Segments/" + name) != (BUNDLED / name).read_bytes():
                    raise ValueError(f"Archive mismatch for {name}")
    if upstream:
        verify(upstream, TAR)
    recover = ROOT / "recovery/recover.py"
    out.mkdir(parents=True, exist_ok=True)
    target = out / "F1Segments"
    if target.exists():
        # Never overwrite a user's checkout. Verify existing bytes first.
        with ZipFile(archive) as z:
            for entry in z.infolist():
                if not entry.is_dir() and (out / entry.filename).read_bytes() != z.read(entry):
                    raise FileExistsError(f"Modified file {entry.filename}. Use a clean location.")
        generated(target, False)
        run(recover, target)
        print(f"Verified existing {target}")
        return
    with TemporaryDirectory(dir=out, prefix="init-") as tmp:
        base = Path(tmp).resolve()
        with ZipFile(archive) as z:
            for item in z.infolist():
                path = (base / item.filename).resolve()
                if not path.is_relative_to(base / "F1Segments"):
                    raise ValueError(item.filename)
            z.extractall(base)
        root = base / "F1Segments"
        run(root / "prepare.py", *([upstream.resolve()] if upstream else []))
        generated(root, True)
        run(recover, root)
        root.rename(target)
        print(f"Prepared {target}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, help="F1Segments_Lean4_v30.zip")
    parser.add_argument("upstream", type=Path, nargs="?", help="optional pinned upstream tar.gz")
    parser.add_argument("--output", type=Path, default=VENDOR, help="parent directory for F1Segments")
    args = parser.parse_args()
    prepare(args.archive, args.upstream, args.output.resolve())
