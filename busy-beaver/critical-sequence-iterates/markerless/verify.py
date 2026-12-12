"""Recheck the binary blank-tape machines without running a huge descent.
Usage: python -B verify.py   (Python 3.10+, no packages)
"""
from pathlib import Path
from functools import lru_cache
import re

if not __debug__:
    raise SystemExit("Run with assertions enabled.")
HERE = Path(__file__).resolve().parent
CASES = [(2, 27, 2), (3, 27, 2), (4, 29, 4), (5, 30, 4)]
# Literal state numbers in the distributed tables, not a second numbering.
CORE = """
*    0L6
*    1R7
1L2  1R3
1L9  1L4
1R5  1R19
0L17 1L4
1L15 0R7
0R8  1R12
1L9  0L14
0R10 1R19
0R8  0L11
0R19 1R12
0L16 0L13
1L20 1L14
0L9  *
0R5  1R10
0L17 0L11
1R18 0R3
0L1  1L13
1R18 0L20
""".strip().splitlines()


def read_machine(d, n):
    tab = {}
    lines = (HERE / f"R{(1<<d)+1}-{n}.txt").read_text(encoding="ascii").splitlines()
    assert len(lines) == n
    for i, line in enumerate(lines, 1):
        num, *pair = line.split()
        assert int(num) == i and len(pair) == 2
        for b, op in enumerate(pair):
            assert re.fullmatch(r"[01][LR](0|[1-9][0-9]*)", op)
            assert 0 <= int(op[2:]) <= n
            if i <= 20:
                assert CORE[i-1].split()[b] in ("*", op)
            tab[i, b] = int(op[0]), (1 if op[1] == "R" else -1), int(op[2:])
    return tab


def step(tab, tape, q, i):
    c, move, q1 = tab[q, int(i in tape)]
    if c:
        tape.add(i)
    else:
        tape.discard(i)
    return q1, i + move


def window(tab, used, name, q, i, word, end_q, end_i, result):
    """Exit may be outside. A read outside this finite word is forbidden."""
    tape = {j for j, a in enumerate(word) if a == '1'}
    goal = {j for j, a in enumerate(result) if a == '1'}
    assert len(word) == len(result)
    for t in range(100):
        if q == end_q and (end_i is None or i == end_i) and tape == goal:
            return t
        assert q and 0 <= i < len(word), (name, t, q, i, tape, result)
        used.add((q, int(i in tape)))
        q, i = step(tab, tape, q, i)
    raise AssertionError((name, 'step limit'))


def controls(tab, d, delta):
    h = d - 1
    v = delta - h
    used = {(i, b) for i, ops in enumerate(CORE, 1)
            for b, op in enumerate(ops.split()) if op != '*'}
    specs = [
        ("seed", 1, 0, "0" * (h + 3 + v), 14, h-1, "1"*h + "010" + "1"*v),
        ("trial", 2, h, "1"*h + "01101", 14, -1, "0"*(h+4) + "1"),
        ("push", 2, 1, "101111", 19, 6, "100001"),
        ("square", 2, 1, "10101", 19, 5, "11001"),
        ("halt", 1, 1, "10011", 0, None, "11101"),
    ]
    for k in range(3, d + 2):
        specs.append((f"gap{k}", 1, 1, "1"+"0"*k+"1", 14, -1, "0"*(k+1)+"1"))
    times = [window(tab, used, *case) for case in specs]
    assert set(tab) == used, ("unchecked instructions", set(tab) - used)
    return times


def direct(W):
    a = {W: [W, *range(1, W+1)]}
    for r in range(W-1, 0, -1):
        row = [W, r+1]
        for j in range(2, W+1):
            row.append(a[row[-1]][r+1])
        a[r] = row
    return a


@lru_cache(maxsize=100000)
def Z(u, v):
    if u == 0:
        return v-1
    assert v >= 2
    if (v-1) & (v-2) == 0:
        return 0
    return Z(Z(u, v+1), u)


def arithmetic():
    pairs = tower = 0
    first = {}
    for n in range(1, 9):
        W = 1 << n
        a = direct(W)
        for u in range(1, W):
            for v in range(2, W+2):
                C = 1 << (v-2).bit_length()
                assert Z(u, v) == W - a[W-u][C+1-v] < u
                pairs += 1
        z = 1
        for s in range(33):
            next_z = a[1][z]
            assert (z != next_z) == (z != W)
            if z != W:
                first.setdefault(s, n)
            z = next_z
        for p in range(2, W, 2):
            r = W-p-1
            x = p
            for d in range(1, 6):
                x = Z(x+1, x+1) if x else 0
                y = 1
                for _ in range(1 << d):
                    y = a[r][y]
                assert x % 2 == 0 and x == W-y
                tower += 1
    assert first == {0: 1, 1: 2, 2: 3, 3: 5}
    for m in range(1, 257):
        width = m & -m
        a = direct(width)
        z = 1
        for s in range(4):
            next_z = a[1][z]
            assert (z != next_z) == (m % (1 << first[s]) == 0)
            z = next_z
    print(f"Z: {pairs} pairs, squaring: {tower} identities, first orders {first}")
    print("Right-power separation: 1024 checks at k=1..4 and m=1..256")


def block(start, n):
    return set(range(start, start+n))


class Run:
    def __init__(self, tab, q=1, i=0, ones=()):
        self.tab, self.q, self.i, self.ones = tab, q, i, set(ones)
        self.t = 0

    def until(self, test, limit=500000):
        for _ in range(limit):
            assert self.q != 0 and abs(self.i) < 1024, ("unexpected stop or tape cap", self.t)
            self.q, self.i = step(self.tab, self.ones, self.q, self.i)
            self.t += 1
            if test():
                return
        raise AssertionError(("step cap", self.t, self.q, self.i))


def replay(tab, d, delta):
    W = 64
    a = direct(W)

    def finish(run, x, g, count, length):
        bank = g + count + 2
        suffix = block(bank, length)
        for j in range(1, count+1):
            x = W - a[W-x-1][W-x]
            at = g+j if x else bank+length
            expected = block(at-x, x) | suffix
            run.until(lambda: run.q == 1 and run.i == at and run.ones == expected)
            if x == 0:
                return False
        run.until(lambda: run.q == 0, 3)
        assert run.t and run.ones == (block(at-x, x+2) | block(bank+1, length-1))
        return True

    # Inject locally legal positive calls for each gap, including true stops.
    stops = 0
    for x in range(2, 15, 2):
        for count in range(1, d+1):
            run = Run(tab, 14, -2, block(-x, x-1) | block(count+2, 6))
            stops += finish(run, x, 0, count, 6)
    assert stops
    # No artificial initial data here. Check each trial including the retry edge.
    run = Run(tab)
    p = 2
    starts = []
    while p <= 14:
        length = p-2+delta
        def begin():
            g = run.i+2
            return run.q == 14 and run.ones == block(g-p, p-1) | block(g+d+2, length)
        run.until(begin)
        starts.append((p, run.t))
        assert not finish(run, p, run.i+2, d, length)
        p += delta
    print(f"  {7*d} injected trials, {stops} halts; blank (p, step) {starts}, end at {run.t}")


if __name__ == "__main__":
    arithmetic()
    for d, n, delta in CASES:
        tab = read_machine(d, n)
        print(f"R{1+(1<<d)}, {n} states, local steps {controls(tab, d, delta)}")
        replay(tab, d, delta)
