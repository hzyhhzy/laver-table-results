"""Prepare the sources, build the comparison and check its assumptions with Lean."""
from __future__ import annotations

import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from urllib.request import urlopen

from prepare import ROOT, TAR, V30, VENDOR, prepare, prepare_selected, verify
from choice.prepare import SOURCE, prepare as prepare_choice
from bridge.prepare import generate
from check_sources import main as check_sources


def run(cwd: Path, *cmd: str) -> None:
    print(f"[{cwd.name}] {' '.join(cmd)}", flush=True)
    subprocess.run(cmd, cwd=cwd, check=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--v30", type=Path, help="original F1Segments_Lean4_v30.zip")
    parser.add_argument("--hu", type=Path, help="local codeload tar.gz for Roger Hu's pinned commit")
    parser.add_argument("--full", action="store_true", help="build and audit all three projects")
    parser.add_argument("--fresh", action="store_true",
                        help="replay the final module and its dependencies in a fresh Lean kernel environment")
    args = parser.parse_args()
    check_sources()
    choice = ROOT / "choice"
    bridge = ROOT / "bridge"
    if args.v30 is not None:
        verify(args.v30, V30)
    if args.hu is not None:
        verify(args.hu, TAR)
    with TemporaryDirectory(prefix="yarn-hu-") as tmp:
        tarball = args.hu
        if tarball is None and (not (VENDOR / "F1Segments/lakefile.toml").is_file() or
                                not (choice / ".vendor/lt/lakefile.toml").is_file()):
            tarball = Path(tmp) / "upstream.tar.gz"
            print(f"Downloading {SOURCE}", flush=True)
            with urlopen(SOURCE, timeout=180) as response:
                tarball.write_bytes(response.read())
            verify(tarball, TAR)
        if args.v30 is not None:
            prepare(args.v30, tarball, VENDOR)
        else:
            prepare_selected(tarball, VENDOR)
        if tarball is not None:
            prepare_choice(tarball, choice / ".vendor")
    generate()
    run(bridge, "lean", "--version")
    if args.full:
        for project in (ROOT, choice, bridge):
            run(project, "lake", "build")
            run(project, "lake", "env", "lean", "Audit.lean")
    else:
        run(bridge, "lake", "build", "YarnBridge.Conclusion")
    run(bridge, "lake", "env", "lean", "VerifyLTY.lean")
    if args.fresh:
        target = "YarnBridge" if args.full else "YarnBridge.Conclusion"
        run(bridge, "lake", "env", "leanchecker", "-v", "--fresh", target)
    print("Lean verification succeeded.", flush=True)


if __name__ == "__main__":
    main()
