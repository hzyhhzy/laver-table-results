"""Run v30's audit unchanged except for the host filesystem's sort order.

On Windows, pathlib.Path compares names without regard to case, reversing
two adjacent entries of the Linux manifest. Sort on their POSIX spellings.
The dependency digest comparison and the Lean checks remain byte-for-byte
identical. Keep the original audit.py and dependencies.sha256 untouched.
"""
import hashlib
import os
from pathlib import Path
import subprocess
import sys

root = Path(sys.argv[1]).resolve()
source = (root / "audit.py").read_bytes()
if hashlib.sha256(source).hexdigest() != '80b891191ec1d2d5aab44ae056e17d9838dd43fc00b439208207c3ad2135b8d3':
    raise SystemExit("Please use audit.py from the original v30 archive.")
old = b'root/"F1PA/HuBase.lean"])'
new = b'root/"F1PA/HuBase.lean"], key=lambda p: p.relative_to(root).as_posix())'
if source.count(old) != 1:
    raise SystemExit("Unexpected audit source")
path = root / "audit_posix_order.py"
patched = source.replace(old, new)
if path.exists() and path.read_bytes() != patched:
    raise FileExistsError(path)
path.write_bytes(patched)
subprocess.run([sys.executable, "-X", "utf8", path], cwd=root, check=True,
               env={**os.environ, "PYTHONUTF8": "1"})
subprocess.run(["lake", "env", "lean", "AllAxioms.lean"], cwd=root, check=True)
