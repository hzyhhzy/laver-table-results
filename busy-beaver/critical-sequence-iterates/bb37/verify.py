"""Bounded checks of the literal 37-state machine. Run python -B verify.py."""

from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
START, DISPATCH, COPY, COUNT = 1, 2, 6, 16

# The public unary Z evaluator. State numbers refer to K_i in the paper.
# A dash marks one of the three arms handled by a separate window below.
CORE = """
1  0R1  1R12
2  -    1R7
3  1L2  1R3
4  1L9  1L4
5  1R5  1R19
6  0L17 1L4
7  1L15 0R7
8  -    0L6
9  1L9  0L14
10 0R10 1R19
11 0R1  0L11
12 0R19 1R12
13 0L16 0L13
14 1L20 1L14
15 0L9  -
16 0R5  1R10
17 0L17 0L11
18 1R18 0R3
19 0L8  1L13
20 1R18 0L20
"""
PHYSICAL = (0, 30, 10, 9, 4, 20, 3, 11, 2, 5, 19, 29, 27, 17, 6, 12, 18, 28, 8, 16, 7)


def decode(code):
    assert re.fullmatch(r"[01][LR][0-9]+", code), code
    return int(code[0]), 1 if code[1] == "R" else -1, int(code[2:])


def read_table():
    rows = (HERE / "transitions.txt").read_text(encoding="ascii").splitlines()
    assert len(rows) == 37
    table = {}
    for expected, line in enumerate(rows, 1):
        state, zero, one = line.split()
        assert int(state) == expected
        for bit, code in enumerate((zero, one)):
            table[expected, bit] = decode(code)
            assert table[expected, bit][2] <= 37
    assert {edge for edge, instr in table.items() if instr[2] == 0} == {(32, 0)}
    return table


def check_interfaces(table):
    checked = set()
    assert len(set(PHYSICAL)) == 21
    for line in CORE.strip().splitlines():
        label, zero, one = line.split()
        for bit, code in enumerate((zero, one)):
            if code == "-":
                continue
            ink, move, dest = decode(code)
            key = PHYSICAL[int(label)], bit
            assert table[key] == (ink, move, PHYSICAL[dest]), key
            checked.add(key)

    # Each unbounded sweep has a one-bit invariant. The finite windows
    # below cover its entry and exit. No other tape cells may be read.
    sweeps = {
        (32, 0): "0R0", (32, 1): "1R33",
        (33, 0): "0L34", (33, 1): "1R32",
        (34, 0): "0L35", (34, 1): "1L34",
        (35, 1): "1L35", (36, 1): "1R36",
    }
    for key, code in sweeps.items():
        assert table[key] == decode(code), key
        checked.add(key)

    def window(state, pos, word, dest, final_pos, expected):
        cells = list(map(int, word))
        for _ in range(60):
            assert 0 <= pos < len(cells), (word, pos)
            key = state, cells[pos]
            checked.add(key)
            cells[pos], move, state = table[key]
            pos += move
            if state == dest and pos == final_pos and cells == list(map(int, expected)):
                return
        raise AssertionError((word, dest, final_pos, expected))

    window(START, 0, "0", DISPATCH, 1, "1")
    window(11, 1, "00", 5, -1, "01")
    window(10, 0, "010", COUNT, 2, "101")
    window(10, 0, "0111", COUNT, 4, "0111")
    window(10, 4, "11110110111", COPY, -1, "00000110000")
    window(DISPATCH, 0, "00000000", COPY, 4, "11111010")
    window(DISPATCH, 1, "10001", COPY, -1, "00001")
    window(DISPATCH, 1, "100001", COPY, -1, "000001")
    window(DISPATCH, 0, "001", 32, 3, "110")
    window(35, 2, "000", 36, 1, "111")
    window(36, 6, "1111110", COPY, -1, "0000111")
    assert checked == set(table), set(table) - checked
    print("All 74 arms accounted for by the core, sweep rules and 11 local windows.")


def block(start, length):
    return set(range(start, start + length))


class Tape:
    def __init__(self, table, state=START, ones=()):
        self.table = table
        self.ones = set(ones)
        self.state = state
        self.pos = 0
        self.steps = 0

    def step(self):
        ink, direction, self.state = self.table[self.state, int(self.pos in self.ones)]
        if ink:
            self.ones.add(self.pos)
        else:
            self.ones.discard(self.pos)
        self.pos += direction
        self.steps += 1
        assert abs(self.pos) < 4096 and self.steps <= 2_000_000

    def reach(self, state, pos, ones, limit):
        for _ in range(limit):
            self.step()
            if (self.state, self.pos) == (state, pos) and self.ones == ones:
                return
            assert self.state, ("early halt", self.steps)
        raise AssertionError(("checkpoint missed", state, pos, self.steps))


def laver(width):
    # Compute by increasing column inside each row, going up from the last row.
    table = {width: [width, *range(1, width + 1)]}
    for row in range(width - 1, 0, -1):
        values = [width, row + 1]
        while len(values) <= width:
            values.append(table[values[-1]][row + 1])
        table[row] = values
    return table


def square(rows, x):
    width = len(rows)
    return width - rows[width - x - 1][width - x] if x else 0


def check_finite_tables():
    cases = 0
    for width in (4, 8, 16, 32, 64, 128, 256):
        rows = laver(width)
        for p in range(2, width, 2):
            y = square(rows, p)
            assert y % 2 == 0 and 0 <= y < p
            x = p
            power = rows[width - p - 1]
            for _ in range(10):
                x = square(rows, x)
                power = [power[v] for v in power]
                assert x == width - power[1]
                cases += 1
    print(f"{cases} finite squaring checks, including strict descent on positive even inputs.")


def check_preparation(tape, b):
    # b is the old spare. Its first blank is at the current head.
    assert tape.state == DISPATCH and tape.ones == block(tape.pos - b, b)
    p = b + 3
    right_end = tape.pos + 8
    bank = right_end - (p - 1)
    counter = bank - 6
    gap = counter - 4
    ready = block(gap - p, p - 1) | block(counter, 2) | block(bank, p - 1)
    tape.reach(COPY, gap - 2, ready, 200_000)
    return p, gap, counter, bank


def check_blank_trials(table):
    rows = laver(64)
    tape = Tape(table)
    tape.step()
    logs = []
    for b in (1, 3, 5, 7, 9, 11):
        p, gap, counter, bank = check_preparation(tape, b)
        start = tape.steps
        saved = block(bank, p - 1)
        x, k, positives = p, 2, 0
        while True:
            x = square(rows, x)
            suffix = block(counter, k) | saved
            if not x:
                tape.reach(DISPATCH, counter + k, suffix, 500_000)
                break
            positives += 1
            gap += 1
            tape.reach(DISPATCH, gap, block(gap - x, x) | suffix, 500_000)
            if counter - gap == 2:
                k += 2
                counter -= 2
                gap -= 3
            assert counter - gap == 3
        assert k == 2 * max(1, positives)
        y = k
        for j in (1, 2):
            y = square(rows, y)
            if not y:
                tape.reach(DISPATCH, bank + p - 1, saved, 500_000)
                break
            end = counter + k + j
            tape.reach(DISPATCH, end, block(end - y, y) | saved, 500_000)
        assert not y
        logs.append((p, start, k, tape.steps))
    assert logs == [(4, 182, 2, 369), (6, 632, 2, 2865), (8, 3226, 2, 3609),
                    (10, 4084, 2, 56107), (12, 56712, 2, 119349), (14, 120100, 2, 185449)]
    print("Blank tape (p, entry step, counter, retry step):", logs)


def check_injected_cases(table):
    # Independent of a long blank run, enter short windows on arbitrary runs.
    for b in range(1, 42, 2):
        check_preparation(Tape(table, DISPATCH, block(-b, b)), b)
    for x in (2, 4, 6, 12, 32, 66):
        for k in (2, 4, 8, 60, 130):
            tail = block(2 + k + 4, 17)
            tape = Tape(table, DISPATCH, block(-x, x) | block(2, k) | tail)
            expected = block(-x - 3, x - 1) | block(0, k + 2) | tail
            tape.reach(COPY, -5, expected, 2000)
        for b in (1, 3, 9, 43, 127):
            tape = Tape(table, DISPATCH, block(-x, x) | block(2, b))
            tape.reach(0, 3 + b, block(-x, x + 2) | block(3, b - 1), 500)
    # T(6)=4. Inject immediately before the last counter square and check the
    # arithmetic-to-parity handoff all the way to the physical halt.
    assert square(laver(8), 6) == 4
    for b in (3, 7, 63):
        tape = Tape(table, DISPATCH, block(-6, 6) | block(3, b))
        tape.reach(0, 4 + b, block(-3, 6) | block(4, b - 1), 100_000)
    print("21 preparation, 30 even, 30 odd and 3 injected final-square cases passed.")


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable all checks.")
    table = read_table()
    check_interfaces(table)
    check_finite_tables()
    check_blank_trials(table)
    check_injected_cases(table)


if __name__ == "__main__":
    main()
