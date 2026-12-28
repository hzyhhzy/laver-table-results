"""Run the archived finite-table checks sequentially using only the standard library."""

from pathlib import Path
import subprocess
import sys

CHECKS = (
    "period_probe.py",
    "check28.py",
    "check14.py",
    "check08.py",
    "inspect13.py",
    "check17.py",
    "check_89.py",
    "q_fourth_first_row_20261202.py",
)


def main() -> None:
    here = Path(__file__).resolve().parent
    for name in CHECKS:
        print(f"\nRunning {name}", flush=True)
        # Launch separately to free the period data after each check.
        subprocess.run([sys.executable, "-E", "-B", name], cwd=here,
                       check=True, timeout=240)
    print(f"\nPassed all {len(CHECKS)} bounded checks.")


if __name__ == "__main__":
    main()
