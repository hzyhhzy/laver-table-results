"""Check the original AstraDoubling attachment or the joint 8/9 proof.

This script only uses the standard library. It never downloads an attachment.
See README.md for the pinned toolchains and how to prepare Boundary.
"""
import argparse
import hashlib
import os
from pathlib import Path
import runpy
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SRC = ROOT / "lean"
RAW = "9af6b81bfe1b5d8c02d8dd971565a9fbf20e0bcbf74ef270393b28896cafbd43"
PORT = "c5a6500f96324b2cd97b9e67ea6a9a6a4746b3bfca2049ace285d191ce4d4bcd"
ORIGINAL = "5045d0056413266e57c625dcd7c365b10e377c52"
JOINT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"


def check_digest(data, digest):
    actual = hashlib.sha256(data).hexdigest()
    if actual != digest:
        raise SystemExit(f"SHA-256 mismatch. Expected {digest}, got {actual}")
    print("Verified SHA-256", actual, flush=True)


def compatibility_copy(data):
    for old, new, count in [(b"ite_eq_left", b"if_pos", 9), (b"ite_eq_right", b"if_neg", 15)]:
        if data.count(old) != count:
            raise SystemExit(f"Unexpected occurrence count for {old!r}")
        data = data.replace(old, new)
    check_digest(data, PORT)
    return data


def base_paths(objects):
    base = runpy.run_path(str(ROOT / "audit" / "check.py"))
    base["verify_manifest"]()
    modules = base["graph"]()
    if objects is None:
        objects = SRC / ".lake" / "build" / "lib" / "lean"
    objects = objects.resolve()
    for name in modules:
        if not objects.joinpath(*name.split(".")).with_suffix(".olean").is_file():
            raise SystemExit(f"Missing {name}.olean under {objects}. Build Boundary first.")
    paths = [str(objects)]
    for item in os.environ.get("LEAN_PATH", "").split(os.pathsep):
        if item:
            path = Path(item).resolve()
            if path != objects and (SRC / ".lake" / "build").resolve() not in path.parents:
                paths.append(str(path))
    return paths


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path, help="unmodified AstraDoubling.lean from the cited post")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--original", action="store_true", help="standalone audit in Lean 4.34.1")
    mode.add_argument("--objects", type=Path, help="directory of compiled Boundary objects")
    parser.add_argument("--fresh-all", action="store_true", help="also replay the whole joint import graph")
    args = parser.parse_args()
    if args.original and args.fresh_all:
        parser.error("--fresh-all applies to the joint proof only")
    data = args.file.read_bytes()
    check_digest(data, RAW)
    paths = []
    if not args.original:
        data = compatibility_copy(data)
        paths = base_paths(args.objects)

    cache = SRC / ".lake"
    cache.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="doubling-", dir=cache) as folder:
        stage = Path(folder)
        env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join([folder, *paths]))
        version = subprocess.check_output(["lean", "--version"], env=env, cwd=stage, encoding="utf-8")
        print(version.strip(), flush=True)
        if (ORIGINAL if args.original else JOINT) not in version:
            raise SystemExit("Wrong Lean revision. See README.md for the toolchains.")

        def run(*command, timeout=1350):
            subprocess.run(command, env=env, cwd=stage, check=True, timeout=timeout)

        def build(name, source):
            print(f"Compiling {name}", flush=True)
            (stage / f"{name}.lean").write_bytes(source)
            run("lean", "-j1", "-M", "5700", "-s", "16384", "-o", f"{name}.olean", f"{name}.lean")

        build("AstraDoubling", data)
        run("leanchecker", "-v", "--fresh", "AstraDoubling")
        audit_args = []
        if not args.original:
            for name in ("EightBridge", "EightNine"):
                build(name, (HERE / f"{name}.lean").read_bytes())
                run("leanchecker", "-v", name)
            audit_args.append(str(ROOT / "audit" / "modules.txt"))
        run("lean", "-j1", "-M", "6600", "-s", "32768", "--run", str(HERE / "Audit.lean"), *audit_args)
        if args.fresh_all:
            run("leanchecker", "-v", "--fresh", "EightNine", timeout=21600)
    print("All requested checks passed.", flush=True)


if __name__ == "__main__":
    main()
