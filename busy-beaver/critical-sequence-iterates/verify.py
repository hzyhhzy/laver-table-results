"""Check the numeric two-symbol machines, their controller interfaces, and small runs.

Usage: python -B verify.py (standard library only). State 1 starts; 0 halts.
"""

import argparse
import json
from pathlib import Path
import re

from family.generate import numeric_table


HERE = Path(__file__).resolve().parent
# The arithmetic state numbers in the proof refer to this 20-state unary Z evaluator.
CORE = '''1 0R1 1R12
2 0R19 1R7
3 1L2 1R3
4 1L9 1L4
5 1R5 1R19
6 0L17 1L4
7 1L15 0R7
8 0R0 0L6
9 1L9 0L14
10 0R10 1R19
11 0R1 0L11
12 0R19 1R12
13 0L16 0L13
14 1L20 1L14
15 0L9 0L9
16 0R5 1R10
17 0L17 0L11
18 1R18 0R3
19 0L8 1L13
20 1R18 0L20'''


def read_table(text):
    table = {}
    for number, line in enumerate(text.splitlines(), 1):
        label, *codes = line.split()
        assert int(label) == number and len(codes) == 2
        row = []
        for code in codes:
            match = re.fullmatch(r'([01])([LR])(\d+)', code)
            assert match is not None
            bit, direction, target = match.groups()
            row.append((int(bit), 1 if direction == 'R' else -1, int(target)))
        table[number] = row
    assert all(target == 0 or target in table for row in table.values() for _, _, target in row)
    return table


def window(table, start, head, known, target, final_head, expected):
    """Return the path of (state, symbol) pairs. All exterior cells are arbitrary."""
    cells = dict(known)
    state = start
    path = []
    for _ in range(100 + 2 * len(known)):
        assert state and head in cells, ('outside the specified window', state, head)
        symbol = cells[head]
        path.append((state, symbol))
        bit, move, state = table[state][symbol]
        cells[head] = bit
        head += move
        if (state, head) == (target, final_head) and cells == expected:
            return path
    raise AssertionError(('window did not reach its specified exit', start, target, final_head))


def controller(table, c, *, trim_edge=None):
    def check(start, head, known, target, final_head, expected, *, trims=False):
        path = window(table, start, head, known, target, final_head, expected)
        if trim_edge is not None:
            assert path.count(trim_edge) == int(trims), (start, trim_edge, path)

    k = {int(i): n for i, n in c['core'].items()}
    if trim_edge is not None:
        assert trim_edge[0] not in k.values()
    changed = {(2, 0), (8, 0), (15, 1)}
    if c['fused_copy']:
        changed.update({(7, 0), (15, 0)})
    for i, row in read_table(CORE).items():
        for b, (written, move, dest) in enumerate(row):
            if (i, b) not in changed:
                assert table[k[i]][b] == (written, move, k[dest]), (i, b)
    if c['fused_copy']:
        check(k[7], 0, {-1: 0, 0: 0}, k[9], -2, {-1: 0, 0: 1})

    # An empty waiting argument has its two delimiters at 0 and 1.
    front0, front1 = c['front']
    next_bit = int(not c['erase_marker'])
    before = {-1: 1, 0: 0, 1: 0, 2: 0}
    check(k[8], 0, before, k[14], -2, before | {-1: 0})
    for last, target, final_head in ((1, 0, 4), (0, c['retry'], 3)):
        before = {0: 0, 1: 0, 2: 1, 3: last}
        check(k[8], 0, before, target, final_head,
              before | {0: front0, 1: front1, 2: next_bit})

    # The singleton central block returned by a seeded copy sets up T(x).
    mode = c['extra_trial_bit']
    before = {0: 0, 1: 1, 2: 0}
    check(k[2], 0, before, k[19], 2 + mode, {0: 1, 1: 0, 2: 1})

    # An ordinary internal copy has middle length t+1, t>=3 not a power of two.
    length = c['middle']
    if c['recount']:
        for middle in range(4, length + 3):
            if middle < length + 2 and (middle - 1) & (middle - 2) == 0:
                continue
            before = {0: 0} | dict.fromkeys(range(1, middle+1), 1)
            if middle < length + 2:
                before[middle+1] = 0
            check(k[2], 0, before, k[19], 1, before)
        if length == 1:
            # Every ordinary middle has at least four bits; this branch only reads three.
            before = {0: 0, 1: 1, 2: 1, 3: 1}
            check(k[2], 0, before, k[19], 1, before)
    else:
        assert length == 2
        before = {0: 0, 1: 1, 2: 1, 3: 1, 4: 1}
        check(k[2], 0, before, k[19], 5, {0: 0, 1: 0, 2: 0, 3: 0, 4: 1})

    # The setup-copy exit opens the gap and starts the first squaring.
    left, right = c['left_trim'], c['right_trim']
    first_gap = mode-left
    start = min(first_gap-1, -1)
    end = length+2+right
    before = {i: int(i<0 or 1<=i<=length+1 or i>=length+3) for i in range(start,end+1)}
    after = {i: int(i<first_gap-1) for i in before}
    check(k[2], 0, before, k[14], first_gap-2, after, trims=True)

    # The retry head starts at 3 relative to the old bank-end delimiter.
    h, seed, tag = c['shift'], c['copy_seed'], length+6+right
    preload = 2+right-h
    before = dict.fromkeys(range(tag+1), 0) | {0: front0, 1: front1, 2: next_bit}
    wanted = set(range(h)) | set(range(h+1,h+length+1)) | {tag}
    wanted.update(range(h+length+2,h+length+2+preload))
    entry = c['copy_entry']
    if entry == 2:
        assert seed == 0
        wanted.add(h)  # the first instruction of the unseeded copier has already executed
    assert entry in ((14,) if seed else (2, 3))
    check(c['retry'], 3, before, k[entry], h-int(entry!=3),
          {i: int(i in wanted) for i in before})


class Tape:
    def __init__(self, table, state, head, ones):
        self.table, self.state, self.head = table, state, head
        self.ones = set(ones)
        self.steps = 0

    def step(self):
        bit, move, self.state = self.table[self.state][int(self.head in self.ones)]
        if bit:
            self.ones.add(self.head)
        else:
            self.ones.discard(self.head)
        self.head += move
        self.steps += 1
        assert abs(self.head) < 4500

    def until(self, predicate, limit):
        stop = self.steps + limit
        while not predicate(self) and self.state and self.steps < stop:
            self.step()
        assert predicate(self), (self.state, self.head, self.steps)


def interval(start, length):
    return set(range(start, start+length))


def forward(width):
    """Positive representatives in the ordinary finite Laver table."""
    rows = {width: [width, *range(1, width+1)]}
    for a in range(width-1, 0, -1):
        row = [width, a+1]
        while len(row) <= width:
            row.append(rows[row[-1]][a+1])
        rows[a] = row
    return rows


def check_squaring_identity(max_depth):
    checks = 0
    for width in (2, 4, 8, 16, 32, 64, 128):
        table = forward(width)
        z = [1]
        for _ in range(64):
            z.append(table[1][z[-1]])
        for s in range(1, 33):
            assert z[2*s] == table[(z[s]-1) or width][z[s]]
        for p in range(2, width, 2):
            r, x = width-p-1, p
            power = table[r]
            for _ in range(max_depth):
                x = width-table[width-x-1][width-x] if x else 0
                power = [power[value] for value in power]
                assert x == width-power[1]
                checks += 1
    return checks


def replay(table, c):
    f = forward(64)
    k8, k14 = c['core']['8'], c['core']['14']
    depth = c['middle']+1+c['left_trim']+c['right_trim']-c['extra_trial_bit']
    assert c['kappa'] == 2**depth

    def square(x):
        return len(f)-f[len(f)-x-1][len(f)-x] if x else 0

    def check_return(t, p, first_gap, bank, b, rounds):
        suffix = interval(bank,b) | {bank+b+2}
        x = p
        for j in range(1, rounds+1):
            x = square(x)
            head = first_gap+j if x else bank+b
            expected = interval(head-x,x) | suffix
            t.until(lambda a:(a.state,a.head)==(k8,head) and a.ones==expected, 1100000)
            if not x:
                return False
            if j<rounds:
                t.step()
        t.until(lambda a:a.state==0, 6)
        assert len(t.ones)==x+b+1+sum(c['front'])-int(c['erase_marker'])
        return True

    positive = 0
    for p in (2,4,6,8,10,12,14):
        for d in range(1,depth+1):
            bank, b = d+2, 6
            t = Tape(table,k8,0,interval(-p,p) | interval(bank,b) | {bank+b+2})
            t.step()
            positive += int(check_return(t,p,0,bank,b,d))

    # For the actual blank-tape machine verify whole consecutive trials.
    t = Tape(table,1,0,())
    b = c['initial_bank']
    bias = c['shift']+c['copy_seed']+c['extra_trial_bit']-c['left_trim']
    assert b + bias == 2
    starts = []
    for _ in range(5):
        p=b+bias
        b+=2
        def initial_square(a):
            g=a.head+2; bank=g+depth+2
            return a.state==k14 and a.ones==interval(g-p,p-1)|interval(bank,b)|{bank+b+2}
        t.until(initial_square, 100000)
        g = t.head+2
        starts.append((p,t.steps))
        assert not check_return(t,p,g,g+depth+2,b,depth)
        t.step()
    return starts,positive


def check_earlier_machines():
    expected = {"kappa16.txt": (32, 16, -1), "kappa32.txt": (33, 32, 1)}
    certificates = json.loads((HERE / "machines.json").read_text(encoding="utf-8"))
    assert sorted(cert["file"] for cert in certificates) == sorted(expected)
    for cert in certificates:
        machine = read_table((HERE / cert['file']).read_text(encoding="ascii"))
        assert len(machine) == cert['states']
        bias = cert['shift'] + cert['copy_seed'] + cert['extra_trial_bit'] - cert['left_trim']
        assert cert['initial_bank'] == 0 and bias == 2
        offset = 1 - bias + sum(cert['front']) - int(cert['erase_marker'])
        assert (len(machine), cert['kappa'], offset) == expected[cert['file']]
        controller(machine, cert)
        starts, positive = replay(machine, cert)
        print(f"{cert['file']}: {len(machine)} states, {cert['kappa']-3} iterations of q, "
              f"{positive} positive short-gap controls, blank (p, step) = {starts}")


def check_extended_machines(extras):
    base_dir = HERE / "bb34"
    base = (base_dir / "transitions.txt").read_text(encoding="ascii")
    base_roles = json.loads((base_dir / "roles.json").read_text(encoding="utf-8"))
    assert numeric_table(0) == base
    for extra in extras:
        machine = read_table(numeric_table(extra))
        assert len(machine) == 34 + extra
        cert = dict(base_roles)
        cert["core"] = {k: state + extra for k, state in cert["core"].items()}
        cert["retry"] += extra
        cert["initial_bank"] += extra
        cert["left_trim"] += extra
        cert["kappa"] = 1 << (7 + extra)

        # Boot writes n extra ones followed by 110, then enters the retry code.
        blank = dict.fromkeys(range(extra + 3), 0)
        initialized = {i: int(i < extra + 2) for i in blank}
        trim_edge = (34 + extra, 1)
        boot = window(machine, 1, 0, blank, cert["retry"], extra + 3, initialized)
        assert trim_edge not in boot
        controller(machine, cert, trim_edge=trim_edge)
        if extra in (0, 1, 3, 13, 32):
            starts, positive = replay(machine, cert)
            assert [p for p, _ in starts] == [2, 4, 6, 8, 10] and positive > 0
            if extra == 0:
                assert [steps for _, steps in starts] == [109, 347, 737, 3277, 4083]
            print(f"{len(machine)} states, {cert['kappa'] - 3} iterations of q, "
                  f"{positive} positive short-gap controls, blank (p, step) = {starts}")


def main():
    if not __debug__:
        raise SystemExit("Run without -O so the proof checks are enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("selection", nargs="?", default="all", choices=("all", "bb34", "family"))
    selection = parser.parse_args().selection
    depth = 7 if selection == "bb34" else 39
    print(f"{check_squaring_identity(depth)} even-input squaring checks through depth {depth}")
    if selection == "all":
        check_earlier_machines()
    extras = range(1) if selection == "bb34" else range(33)
    check_extended_machines(extras)
    print(f"Controller checks passed for {34 + extras.start} through {33 + extras.stop} states.")


if __name__ == '__main__':
    main()
