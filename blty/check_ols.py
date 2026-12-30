"""Finite checks for OLS, its comparison with BLTY_1 and the one-row proof.

No unbounded table search, truth predicates or large cardinals are tested.
Run from the repo root with python blty/check_ols.py.
"""

from random import Random
from unittest.mock import patch

from check import Table, trial
import ols


def compose(table, x, y):
    return (table.star(x, y + 1) - 1) & table.mask


def scan(table, n):
    """Compare the literal suffix rule with scanning a single prefix product."""
    f = table.star
    cells, y = [3, 3], 1 << n
    for _ in range(2 * table.s):
        if not y or y % 2:
            break
        old, p = cells.copy(), table.nu(y)
        prefix, out = 0, []
        for i, value in enumerate(old):
            a = f(prefix, value)
            assert a == cells[i] and a % 4 == 3
            r = f(a, a - 2)
            assert table.nu(r) == table.nu((a + 1) & table.mask) >= 2
            out.append(f(r, a))
            prefix = compose(table, r, prefix)
            cells[i:] = [f(r, u) for u in cells[i:]]
            y = f(r, y)
        assert cells == out
        assert table.act(prefix, p) == table.nu(y) > 0
        cells.append(cells[-1])
        y //= 2
    assert y == 0 or y % 2
    return bool(y)


def first_scans(table):
    """Projection facts and position identities used at OLS input 3."""
    if table.s < 4:
        return
    act = table.act
    assert act(4, 3) == 4
    if table.s == 4:
        return
    k = compose(table, 4, 2)
    a, d = k + 1, k - 1
    r = table.star(a, d)
    assert a == table.star(4, 3)
    assert act(a, 0) == 3 and act(a, 1) == 4
    assert act(r, 4) == act(k, 2) == act(1, 4)
    assert act(r, act(a, 2)) == act(k, act(1, 3))
    assert act(k, 4) == act(1, act(1, 4))
    assert act(a, 3) == act(1, 4)
    assert act(a, 2) <= act(a, 3)
    if act(a, 3) < table.s:
        assert act(a, 2) <= act(a, 3) - 1


def factor_checks(table, rng):
    """Compute witnesses, rather than comparing only the numerical actions."""
    f, m = table.star, table.m

    def mul(x, y):
        return compose(table, x, y)

    def braid(x, b):
        # Return H in (x b)-1 = H x (b-1). The initial x is kept separate.
        assert table.nu(x) > table.nu(b)
        z, q, tail = x, b, 0
        for i in range(table.s + 1):
            if not z:
                assert f(mul(tail, x), b) == mul(x, b)
                assert mul(tail, mul(x, b - 1)) == mul(x, b) - 1
                return tail
            if i:
                tail = mul(z, tail)
            q = f(z, q)
            z = f(q, z)
        raise AssertionError("the increasing critical positions did not saturate")

    if table.s <= 9:
        samples = ((n, q) for n in range(0, m, 4) for q in range(0, m, 4))
    else:
        samples = ((4 * rng.randrange(m // 4), 4 * rng.randrange(m // 4))
                   for _ in range(700))

    cases = 0
    for n, q in samples:
        k = mul(n, 2)
        a, d = k + 1, k - 1
        h = mul(braid(n, 2), n)
        assert mul(h, 1) == d
        # d^2 = b (K J), where d = h J and d J = K d.
        b = mul(f(d, h), f(k, h))
        assert mul(b, mul(k, 1)) == mul(d, d)

        # Group the two reads of a cell with q intervening on its left.
        e = f(a, d)
        E, A = f(q, e), f(q, a)
        w = mul(E, q)
        z = mul(w, k)
        rest = braid(w, k)
        v = f(E, mul(q, d))
        assert z - 1 == mul(rest, mul(f(v, E), v))
        assert z + 1 == f(E, A) and E == f(A, f(q, d))
        actual = mul(f(z + 1, z - 1), E)
        c = f(z + 1, mul(rest, f(v, E)))
        assert actual == mul(c, f(A, mul(q, mul(d, d))))
        c = mul(c, f(A, f(q, b)))
        assert actual == mul(c, f(A, mul(mul(q, k), 1)))
        cases += 1
    return cases


def check_depth(rounds):
    """Lengths and upper bounds for depth excess. No large term trees."""
    assert 1 <= rounds <= 100
    cuts = [(0, 0)]
    for t in range(rounds):
        cuts.append(cuts[-1])
        for i in range(t + 1):
            k, e = cuts[i + 1]
            assert e <= 1 + max(0, t - i - 2)
            if t - i < 2:
                length, cost = 1, k + max(1, e)
            else:
                length, cost = k + 1, k + e + 1
            for j in range(i + 1, len(cuts)):
                z, old = cuts[j]
                if j > i + 1 and t - i >= 2:
                    assert z - k >= t - i - 1
                cuts[j] = z + length, max(old, cost - z)
        assert cuts[-1][1] <= 1


def one_row(table):
    """Check the auxiliary stream and the identities for moving generators."""
    f, s = table.star, table.s

    def mul(x, y):
        return compose(table, x, y)

    def power(x, k):
        value = 0
        while k:
            if k & 1:
                value = mul(x, value)
            x = mul(x, x)
            k >>= 1
        return value

    history = [0]
    lengths = [0]
    past, prefix, reads = [], [], []
    total, g = power(1, 2), 2
    for t in range(2 * s):
        history.append(history[-1])
        lengths.append(lengths[-1])
        past.append(history.copy())
        row, actions, size = [0], [], 0
        for i in range(t + 1):
            k = mul(row[-1], history[i + 1])
            a = f(k, 1)
            if t - i < 2:
                r = f(a, a)
                size += 1
            else:
                r = f(a, mul(k, 1))
                size += size + lengths[i + 1] + 1
            assert table.nu(r) == table.act(k, 1)
            actions.append(r)
            row.append(mul(r, row[-1]))
            history[i + 1] = mul(row[-1], history[i + 1])
            lengths[i + 1] += size
        prefix.append(row)
        reads.append(actions)
        total = mul(row[-1], total)
        assert g < lengths[-1] + 2
        g = lengths[-1] + 2
        assert total == power(1, g)
        assert table.nu(row[-1]) >= min(s, t + 1)

    # Transport to a terminal cut. This tests the algebra of the lifting
    # argument, without treating finite tables as models of set theory.
    cases = 0
    for i in range(min(6, 2 * s - 3)):
        for end in range(i + 3, min(2 * s, i + 9) + 1):
            z, shift = {end: 1}, 0
            A, B, K, H, Y, R = {}, {}, {}, {}, {}, {}
            for t in reversed(range(i, end)):
                A[t] = f(shift, prefix[t][i])
                R[t] = f(shift, reads[t][i])
                shift = mul(shift, prefix[t][i])
                z[t] = f(shift, 1)
                B[t] = f(shift, past[t][i + 1])
                K[t] = mul(B[t], A[t])
                H[t] = f(K[t], z[t + 1])
                Y[t] = mul(K[t], z[t + 1])
                assert f(A[t], z[t + 1]) == z[t]
                assert mul(H[t], K[t]) == Y[t]
                if t >= i + 2:
                    assert R[t] == f(H[t], Y[t])
                if t + 1 < end:
                    assert K[t + 1] == mul(mul(R[t], K[t]), A[t + 1])
                    assert H[t + 1] == f(R[t], H[t])

            for start in range(i + 2, end):
                G = mul(mul(H[start], B[start]), f(z[start], A[start]))
                for t in range(start + 1, end):
                    last = R[t - 1]
                    assert mul(G, z[start]) == mul(H[t], last)
                    Q = f(last, mul(Y[t - 1], A[t]))
                    assert Y[t] == mul(Q, last)
                    Z = f(H[t], Q)
                    W = f(mul(H[t], Q), last)
                    assert R[t] == mul(W, Z)
                    G = mul(Z, G)
                    assert mul(G, z[start]) == mul(R[t], H[t])
                    cases += 1
    for n in range(s):
        p = n
        for row in prefix:
            if 0 < p < s:
                value = table.act(row[-1], p)
                p = value - 1 if value < s else s
        assert p == 0 or p == s
        if trial(table, 1, n):
            assert p == 0
    return cases


def main():
    if not __debug__:
        raise SystemExit("Run without -O so the checks execute.")
    rng = Random(381)
    check_depth(80)
    factors = local = 0
    first, previous = {}, set()
    for s in range(1, 17):
        table = Table(s)
        first_scans(table)
        local += one_row(table)
        if s >= 2:
            factors += factor_checks(table, rng)
        hits = {n for n in range(s) if scan(table, n)}
        assert previous <= hits
        previous = hits
        for n in sorted(hits):
            first.setdefault(n, s)
        for n in range(s):
            if s <= 3:
                with patch.object(ols, "count", lambda start: (s,)):
                    assert ols.OLS(n) == (s if n in hits else None)
            if table.act(2, n) + 1 in hits:
                assert trial(table, 1, n)
    assert first == {0: 1, 1: 2, 2: 5}
    print("OLS first successes through order 16:", first)
    print("Paired-read factorizations:", factors)
    print("Moving-generator factorizations:", local)
    print("OK: all positions in orders 1..16 and 80 rounds of depth bounds")


if __name__ == "__main__":
    main()
