"""Package a verified, source-only checkout without native build products."""
from __future__ import annotations
import argparse
from hashlib import sha256
from pathlib import Path
import zipfile
from prepare import ROOT, V30, VENDOR, generated, verify

RECOVERED = ["OrdinaryPreTransport", "ConcreteOpenCriticalOriginDense",
             "ConcreteOpenCriticalOriginSigns", "ConcreteOpenCriticalOriginArithmetic"]


def files(root: Path) -> dict[str, Path]:
    wanted = {}
    for directory in ["F1PA", "F1Segments", "LT", "LTF"]:
        for p in (root / directory).rglob("*.lean"):
            wanted[p.relative_to(root).as_posix()] = p
    for p in root.iterdir():
        if p.is_file() and p.name != "audit_posix_order.py":
            wanted[p.name] = p
    return wanted


def write_zip(dst: Path, contents: dict[str, Path]) -> None:
    dst.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(dst, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=8) as z:
        for name, path in sorted(contents.items()):
            info = zipfile.ZipInfo(name, date_time=(2026, 12, 28, 0, 0, 0))
            info.external_attr = 0o100644 << 16
            z.writestr(info, path.read_bytes(), compress_type=zipfile.ZIP_DEFLATED, compresslevel=8)
    with zipfile.ZipFile(dst) as z:
        assert z.testzip() is None
        assert set(z.namelist()) == set(contents)
        assert all(z.read(key) == path.read_bytes() for key, path in contents.items())
    print(dst.name, len(contents), "files", dst.stat().st_size, "bytes", sha256(dst.read_bytes()).hexdigest())


def bundle(archive: Path, mode: str) -> None:
    verify(archive, V30)
    vendor = VENDOR / "F1Segments"
    generated(vendor, False)
    upstream = files(vendor)
    with zipfile.ZipFile(archive) as z:
        originals = {n.removeprefix("F1Segments/") for n in z.namelist() if not n.endswith("/")}
        for key in originals:
            if upstream[key].read_bytes() != z.read("F1Segments/" + key):
                raise ValueError("Changed original file " + key)
    generated_files = {line.split("  ")[1] for line in (vendor/"dependencies.sha256").read_text().splitlines()}
    expected = originals | generated_files | {"F1PA/" + name + ".lean" for name in RECOVERED}
    if set(upstream) != expected:
        raise ValueError("Unexpected source set " + repr(set(upstream) ^ expected))
    out = ROOT / "dist"
    if mode in ("recovery", "all"):
        sources = {"F1Segments/" + key: path for key, path in upstream.items()}
        for name in ["portable_audit.py", "RECOVERY.zh-CN.md"]:
            sources["F1Segments/" + name] = ROOT / "recovery" / name
        write_zip(out / "F1Segments_v30_recovered.zip", sources)
    if mode in ("yarn", "all"):
        from check_sources import main as check_sources
        check_sources()
        sources = {"lty-i3/.vendor/F1Segments/" + key: path for key, path in upstream.items()}
        for file in ["README.md", "README.zh-CN.md", "verify.py", "lean-toolchain", "lakefile.toml", "lake-manifest.json",
                     "YarnI3.lean", "Audit.lean", "prepare.py", "bundle.py", "check_sources.py", ".gitignore"]:
            sources["lty-i3/" + file] = ROOT / file
        for p in (ROOT / "inputs/v30").rglob("*"):
            if p.is_file() and p.name != "audit_posix_order.py" and "__pycache__" not in p.parts:
                sources["lty-i3/" + p.relative_to(ROOT).as_posix()] = p
        for folder in ["YarnI3", "recovery", "reports", "docs"]:
            for p in (ROOT/folder).rglob("*"):
                if p.is_file() and p.suffix in {".lean", ".py", ".md", ".txt", ".json"}:
                    sources["lty-i3/" + p.relative_to(ROOT).as_posix()] = p
        for file in ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "YarnChoice.lean",
                     "Audit.lean", "prepare.py", ".gitignore"]:
            sources["lty-i3/choice/" + file] = ROOT / "choice" / file
        for p in (ROOT / "choice/YarnChoice").rglob("*.lean"):
            sources["lty-i3/" + p.relative_to(ROOT).as_posix()] = p
        dep = ROOT / "choice/.vendor/lt"
        extras = files(dep)
        extras = {k: v for k, v in extras.items() if k.startswith(("LT/", "LTF/")) or
                  k in ("lake-manifest.json", "lakefile.toml", "lean-toolchain", "LT.lean",
                        "LTF.lean", "README.md", "README.zh-CN.md")}
        if len(extras) < 4000 or "LTF/CHOICE/LiftMasterStep.lean" not in extras:
            raise ValueError("Run choice/prepare.py before packaging")
        for key, p in extras.items():
            sources["lty-i3/choice/.vendor/lt/" + key] = p
        from bridge.prepare import generate as link_hu
        for file in ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "YarnBridge.lean",
                     "VerifyLTY.lean", "Audit.lean", "prepare.py", ".gitignore"]:
            sources["lty-i3/bridge/" + file] = ROOT / "bridge" / file
        for p in [*(ROOT / "bridge/YarnBridge").rglob("*.lean"), *link_hu()]:
            sources["lty-i3/" + p.relative_to(ROOT).as_posix()] = p
        write_zip(out / "YarnI3_Lean4.zip", sources)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--mode", default="all", choices=["all", "recovery", "yarn"])
    args = parser.parse_args()
    bundle(args.archive, args.mode)
