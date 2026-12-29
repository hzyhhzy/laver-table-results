"""Bounded regression checks. No call searches for arbitrarily high orders."""

from array import array
from math import comb
from unittest.mock import patch

import blty


class Table:
    """Keep only one period per row, with explicit resource bounds."""

    def __init__(self, s):
        if not 1 <= s <= 16:
            raise ValueError("table order outside 1..16")
        self.s = s
        self.m = 1 << s
        self.mask = self.m - 1
        self.rows = [range(self.m)] + [None] * self.mask
        for a in range(self.mask, 0, -1):
            row = array("H", [0])
            b = (a + 1) & self.mask
            while b:
                assert b > a and len(row) < self.m
                row.append(b)
                b = self.star(b, a + 1)
            assert len(row) & (len(row) - 1) == 0
            self.rows[a] = row

    def star(self, a, b):
        row = self.rows[a & self.mask]
        return row[b & (len(row) - 1)]

    def nu(self, x):
        return (x & -x).bit_length() - 1 if x else self.s

    def act(self, a, p):
        return self.nu(self.star(a, 1 << p))


def trial(table, mark, x):
    """Compute one trial two ways, on the main column and on its valuation."""
    assert 0 <= x < table.s and 0 <= mark <= 6
    w = [(1, mark)]
    y, p = 1 << x, x
    f = table.star
    for _ in range(2 * table.s):
        if not y or y % 2:
            break
        assert len(w) <= 4096
        expanded = []
        for a, d in w:
            if d > 0:
                expanded.append((a, d - 1))
            expanded.append((a, d))

        # Accumulate a single composite row instead of rebuilding each suffix.
        w = []
        prefix = 0
        for a, d in expanded:
            a = f(prefix, a)
            r = f(a, f(a, a) - 1)
            prefix = (f(r, prefix + 1) - 1) & table.mask
            w.append((f(r, a), d))
            y = f(r, y)
        p = table.act(prefix, p)
        assert p == table.nu(y) and p > 0
        if p == table.s:
            return False
        y //= 2
        p -= 1
    assert y == 0 or y % 2
    return bool(y)


def compare(table):
    hits = set()
    for mark in range(7):
        for x in range(table.s):
            ok = trial(table, mark, x)
            if ok:
                assert x == 0 or (mark, x - 1) in hits
                assert mark == 0 or (mark - 1, x) in hits
                hits.add((mark, x))
            if table.s <= 3:
                # Force the literal definition to try exactly this table.
                with patch.object(blty, "count", lambda start: (table.s,)):
                    assert blty.BLTY(mark, x) == (table.s if ok else None)
                    if x == mark:
                        assert blty.BLTY(x) == (table.s if ok else None)
    return hits


def labels(rounds):
    assert 1 <= rounds <= 60
    born = {(0, 0, 0): 0}
    slots = [((0, 0, 0), 3)]
    for r in range(1, rounds + 1):
        row = []
        for pos, d in slots:
            row.append((pos, max(d - 1, 0)))
            if d:
                y = list(pos)
                y[3 - d] += 1
                z = tuple(y)
                assert z not in born
                born[z] = r
                row.append((z, d))
        slots = row
        assert [p for p, _ in slots] == sorted(born)
        assert len(slots) == sum(comb(r, i) for i in range(4))
        if r >= 3:
            t = r - 3
            left = [
                (0, i, j)
                for i in range(t + 1)
                for j in range(t + 1)
                if (i + j) * (i + j + 1) // 2 + i < max(1, t)
            ]
            right = [(1, 0, k) for k in range(t + 1)]
            assert len(left) == max(1, t)
            assert all(p in born for p in left + right)
    return len(born)


def check_stream(L):
    s, m, f, act = L.s, L.m, L.star, L.act

    def mul(a, b):
        return (f(a, b + 1) - 1) % m

    def power(a, k):
        b = 0
        while k:
            if k & 1:
                b = mul(b, a)
            a = mul(a, a)
            k >>= 1
        return b

    for a in range(1, m, 2):
        h = act(a, 0)
        r = f(a, f(a, a) - 1)
        assert r == f(a, mul(a - 1, 1))
        assert L.nu(r) == h
        assert act(f(r, a), 0) == act(r, h) >= min(s, h + 1)

    # The formula driven by positions reads all main inputs on the same word.
    word = [(1, 3)]
    positions = {n: n for n in range(1, s)}
    hits = {}
    for t in range(2 * s):
        if not positions:
            break
        word = [(a, k) for a, d in word for k in range(max(0, d - 1), d + 1)]
        for i, (a, d) in enumerate(word):
            r = f(a, f(a, a) - 1)
            word[i:] = [(f(r, u), k) for u, k in word[i:]]
            positions = {n: act(r, p) for n, p in positions.items()}
        assert min(act(a, 0) for a, d in word) >= min(t + 2, s)
        hits.update({n: t + 1 for n, p in positions.items() if p == 1})
        positions = {n: p - 1 for n, p in positions.items() if 1 < p < s}
    assert not positions

    # Left birth order b(i,j) lists antidiagonals. Right cells append.
    order = [(a, b - a) for b in range(23) for a in range(b + 1)]
    left = {}
    right = []
    g = 2
    total = power(1, 2)
    for t in range(20):
        if t != 1:
            key = order[len(left)]
            prev = max((k for k in left if k < key), default=None)
            left[key] = left.get(prev, (0, 0, 0))
        n = len(left)
        assert n == max(1, t)
        last = left[max(left)][0]
        right.append(right[-1] if right else (0, 0))
        slots = [f(left[k][0], 1) for k in sorted(left)]
        slots += [f(mul(last, u), 1) for u, _ in right]
        Q = 0
        for i, a in enumerate(slots):
            r = f(a, f(a, a) - 1 if i < n else a)
            slots[i:] = [f(r, u) for u in slots[i:]]
            Q = mul(r, Q)
        assert L.nu(Q) >= min(s, t + 1)
        arow = length = excess = 0
        for i, key in enumerate(sorted(left)):
            u, v, e = left[key]
            read = mul(arow, u)
            r = f(f(read, 1), mul(read, 1))
            arow = mul(r, arow)
            new = length + v + 1
            letter_depth = new + max(e, excess - v)
            excess = max(excess, letter_depth - length)
            length += new
            last = mul(arow, u)
            last_len = length + v
            last_exc = max(e, excess - v)
            left[key] = last, last_len, last_exc
            assert f(last, 1) == slots[i]
            assert last_exc <= t * (t + 1) // 2 + 1
        depth = length + excess
        brow = 0
        for k, (u, expo) in enumerate(right):
            r = mul(brow, u)
            h = f(r, 1)
            brow = mul(f(h, h), brow)
            depth = max(depth, last_len + max(last_exc, expo + k + 1)) + 1
            right[k] = mul(brow, u), expo + k + 1
            assert right[k][0] == power(f(1, 1), right[k][1])
            assert slots[n + k] == f(mul(last, right[k][0]), 1)
        assert Q == mul(f(last, brow), arow)
        total = mul(Q, total)
        nxt = last_len + (t + 1) * (t + 2) // 2 + 2
        assert depth <= nxt and nxt > g
        assert total == power(1, nxt) == mul(Q, power(1, g))
        g = nxt
    return hits


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the checks execute.")
    assert blty.BLTY(0) == blty.BLTY(3, 0) == 1
    print("Permanent cells after 50 splits at mark 3:", labels(50))
    previous = set()
    for s in range(1, 17):
        table = Table(s)
        hits = compare(table)
        assert previous <= hits
        previous = hits
        mark3 = check_stream(table)
        assert set(mark3) == {x for d, x in hits if d == 3 and x}
    print("OK: orders 1..16, marks 0..6, all positions below the order")
    print("OK: 65535 odd cell entries, 320 rounds of the auxiliary schedule")
    print("Positive inputs succeeding by order 16:", sorted((d, x) for d, x in hits if x))
