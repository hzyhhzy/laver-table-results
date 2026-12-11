"""Check the blank-tape machines, one verifier at a time, with the standard library."""

from pathlib import Path
import re
import subprocess
import sys


SUITES = (
    ("row17-26x2", (("transitions.txt", 26, 2),)),
    ("row6-25x2", (("transitions.txt", 25, 2),)),
    ("q5-15x3", (("transitions.txt", 15, 3),)),
    ("q5-10x4", (("transitions.txt", 10, 4),)),
    ("critical-sequence-iterates", (
        ("kappa16.txt", 32, 2), ("kappa32.txt", 33, 2), ("bb34/transitions.txt", 34, 2),
    )),
    ("critical-sequence-iterates/bb37", (("transitions.txt", 37, 2),)),
)


def check_table(path, states, colors):
    lines = path.read_text(encoding="ascii").splitlines()
    assert len(lines) == states, path
    destinations = set()
    for state, line in enumerate(lines, 1):
        label, *edges = line.split()
        assert int(label) == state and len(edges) == colors, (path, line)
        for edge in edges:
            match = re.fullmatch(r"(\d+)[LR](\d+)", edge, re.ASCII)
            assert match, (path, edge)
            ink, target = map(int, match.groups())
            assert ink < colors and target <= states, (path, edge)
            destinations.add(target)
    assert 0 in destinations, path


def main():
    if not __debug__:
        sys.exit("Run without -O so the proof checks are enabled.")
    root = Path(__file__).resolve().parent
    for name, tables in SUITES:
        directory = root / name
        for filename, states, colors in tables:
            check_table(directory / filename, states, colors)
            print(f"\n{name}/{filename}: {states} states, {colors} symbols, "
                  f"{states * colors} instructions", flush=True)
        subprocess.run(
            [sys.executable, "-B", str(directory / "verify.py")], check=True, timeout=180
        )
    print(f"\nAll {sum(len(tables) for _, tables in SUITES)} stored tables and the "
          "generated (34 + n)-state family through n = 32 passed.")


if __name__ == "__main__":
    main()
