"""Print the (34 + n)-state binary machine for n extra states."""

import argparse
from pathlib import Path


BASE_TABLE = Path(__file__).resolve().parents[1] / "bb34" / "transitions.txt"


def numeric_table(extra):
    if extra < 0:
        raise ValueError("The number of extra states must be nonnegative.")
    base = BASE_TABLE.read_text(encoding="ascii")
    if not extra:
        return base

    # The new states 1..extra prepend ones on blank and trim ones on a retry.
    # Old state 1 is the blank initializer, old state 8 finishes the cut.
    output = []
    for state in range(1, extra + 1):
        after_one = state + 1 if state < extra else 8 + extra
        output.append(f"{state} 1R{state + 1} 0L{after_one}")

    for line in base.splitlines():
        label, *instructions = line.split()
        state = int(label)
        row = [str(state + extra)]
        for bit, instruction in enumerate(instructions):
            target = int(instruction[2:])
            if state == 34 and bit == 1:
                # This arm is used only in trial preparation.
                assert instruction == "0L8"
                target = 1
            elif target:
                target += extra
            row.append(instruction[:2] + str(target))
        output.append(" ".join(row))
    return "\n".join(output) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("extra", metavar="n", type=int, help="number of extra states")
    args = parser.parse_args()
    if args.extra < 0:
        parser.error("n must be nonnegative")
    print(numeric_table(args.extra), end="")
